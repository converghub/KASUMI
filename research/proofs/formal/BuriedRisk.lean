import BuriedBand

/-! Exact risk at every precision for the final power, including the zero-noise endpoint. The infimum over all rules is attained. -/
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

variable {s ε : ℝ} {v : Range} (h₀ : 0 ≤ s) (hr : Resolution a s N ε v)

def centerVal (E : Set ℝ) := (sSup E+sInf E)/2

theorem center_inside {Y r : ℝ} {E : Set ℝ} (hy : Y ∈ E)
    (h : ∀ z ∈ E, |z-Y| ≤ 2*r) : |Y-centerVal E| ≤ r := by
  have h1 : ∀ z ∈ E, Y-2*r ≤ z := fun z hz => by linarith only [(abs_le.mp (h z hz)).1]
  have h2 : ∀ z ∈ E, z ≤ Y+2*r := fun z hz => by linarith only [(abs_le.mp (h z hz)).2]
  have hl := le_csInf ⟨Y,hy⟩ h1
  have hu := csSup_le ⟨Y,hy⟩ h2
  have hY : Y ≤ sSup E := le_csSup ⟨Y+2*r,h2⟩ hy
  have hZ : sInf E ≤ Y := csInf_le ⟨Y-2*r,h1⟩ hy
  unfold centerVal
  exact abs_le.mpr ⟨by linarith only [hu,hZ],by linarith only [hl,hY]⟩

def bandRule (s ε : ℝ) (N : ℕ) (H : History a (N-1)) (z : ℝ) :=
  centerVal {x | ∃ A : Train a, A.points.length=N ∧
    history D b y α L hL A (N-1)=H ∧ |scan D b y α A s N-z| ≤ ε ∧ x=readShock D b y α L hL A t}

def guarantee (a : Range) (s ε : ℝ) (N : ℕ) (K : ℝ)
    (E : History a (N-1) → ℝ → ℝ) :=
  ∀ S : Train a, S.points.length=N → ∀ z : ℝ, |scan D b y α S s N-z| ≤ ε →
    |readShock D b y α L hL S t-E (history D b y α L hL S (N-1)) z| ≤ K

include hn ht h₀
include ha hr in
theorem band_upper {K : ℝ} (h : worstRadius v N t ≤ K) :
    guarantee D b y α L hL t a s ε N K (bandRule D b y α L hL t s ε N) := by
  intro S hS z hz
  apply le_trans _ h
  unfold bandRule
  refine center_inside ⟨S,hS,rfl,hz,rfl⟩ ?_
  rintro _ ⟨A,hA,he,hx,rfl⟩
  exact noisy_diameter D b y α L hL t hn ht h₀ hr hA hS he z hx hz ha

include hr in
theorem band_lower {K : ℝ} {E : History a (N-1) → ℝ → ℝ}
    (h : guarantee D b y α L hL t a s ε N K E) : worstRadius v N t ≤ K := by
  obtain ⟨A,B,z,hA,hB,hE,hx,hy,hG⟩ := noisy_pair D b y α L hL t hn ht h₀ hr
  have hp := h A hA z hx
  rw [hE] at hp
  linarith only [hG,(abs_le.mp hp).2,(abs_le.mp (h B hB z hy)).1]

include ha in
theorem minimax_noise (he : 0 ≤ ε) (K : ℝ) :
    (∃ E, guarantee D b y α L hL t a s ε N K E) ↔
       worstRadius (effective a s N ε h₀ he) N t ≤ K := by
  have h := resolves a h₀ he (by omega : 0 < N)
  exact ⟨fun ⟨_,hg⟩ => band_lower D b y α L hL t hn ht h₀ h hg,
    fun hg => ⟨_,band_upper D b y α L hL t ha hn ht h₀ h hg⟩⟩

end Kasumi.Buried
#print axioms Kasumi.Buried.center_inside
#print axioms Kasumi.Buried.band_upper
#print axioms Kasumi.Buried.band_lower
#print axioms Kasumi.Buried.minimax_noise
