import BuriedWidth

/-! An exact minimax value over all estimators. The upper rule is defined by order completeness; numerical evaluation of the feasible interval is a separate issue. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
open Extremal
variable {a : Range} {N : ℕ} {S T : Train a}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (t : ℝ) (ha : a.lo < a.hi) (hn : 2 ≤ N) (ht : t ∈ Icc 0 (window a))

def compatible (N : ℕ) (H : History a (N-1)) : Set ℝ :=
  {z | ∃ A : Train a, A.points.length = N ∧
    history D b y α L hL A (N-1) = H ∧ z = readShock D b y α L hL A t}

def worstRadius (a : Range) (N : ℕ) (t : ℝ) := 32*t*splitRate a N

def midpointRule (N : ℕ) (H : History a (N-1)) :=
  let E := compatible D b y α L hL t N H
  (sSup E+sInf E)/2

include ha hn ht
theorem optimal_error (hs : S.points.length = N) :
    loss D b y α L hL S t (N-1) (midpointRule D b y α L hL t N) ≤ worstRadius a N t := by
  let Y := readShock D b y α L hL S t
  let E := compatible D b y α L hL t N (history D b y α L hL S (N-1))
  let w := worstRadius a N t
  have hy : Y ∈ E := ⟨S,hs,rfl,rfl⟩
  have he (z : ℝ) (hz : z ∈ E) : Y-2*w ≤ z ∧ z ≤ Y+2*w := by
    obtain ⟨A,hA,hE,rfl⟩ := hz
    have hh := abs_le.mp (diameter D b y α L hL t ha hn ht hA hs hE)
    unfold Y w worstRadius
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  have h1 := fun z hz => (he z hz).1
  have h2 := fun z hz => (he z hz).2
  have hl := le_csInf ⟨Y,hy⟩ h1
  have hu := csSup_le ⟨Y,hy⟩ h2
  have hY : Y ≤ sSup E := le_csSup ⟨Y+2*w,h2⟩ hy
  have hZ : sInf E ≤ Y := csInf_le ⟨Y-2*w,h1⟩ hy
  change |Y-(sSup E+sInf E)/2| ≤ w
  exact abs_le.mpr ⟨by linarith only [hu,hZ],by linarith only [hl,hY]⟩

theorem minimax (K : ℝ) :
    (∃ estimate : History a (N-1) → ℝ, ∀ S : Train a, S.points.length=N →
      loss D b y α L hL S t (N-1) estimate ≤ K) ↔ worstRadius a N t ≤ K := by
  refine ⟨?_,fun h => ⟨midpointRule D b y α L hL t N,fun _ he =>
    (optimal_error D b y α L hL t ha hn ht he).trans h⟩⟩
  rintro ⟨E,hE⟩
  have hv := hE _ (ring_count a N 0)
  have hw := hE _ (ring_count a N π)
  rw [loss,ring_history D b y α L hL (by omega : 1 ≤ N-1) (by omega : N-1<N) 0 π] at hv
  rw [loss] at hw
  have hg := ring_gap (a:=a) (N:=N) D b y α L hL t
  by_cases h0 : t=0
  · have hk := (abs_nonneg _).trans hw
    simpa [worstRadius,h0] using hk
  specialize hg ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),ht.2⟩ (show 1 < N by omega)
  unfold worstRadius
  linarith only [hg,(abs_le.mp hv).2,(abs_le.mp hw).1]

end Kasumi.Buried
#print axioms Kasumi.Buried.optimal_error
#print axioms Kasumi.Buried.minimax
