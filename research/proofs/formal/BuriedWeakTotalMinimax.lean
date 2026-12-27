import BuriedWeakTotalError

/-! The same sharp radius, after scaling, holds for the joint error in the two mixture totals. A complete low profile and a complete high profile witness the lower bound. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable (P : Setup) (a : Range) (ξ : ℝ) (B : Rect) (r : ℝ) {t₀ t₁ : ℝ} (i : I)
    {n : ℕ} (s ε : Fin n → ℝ)

def lowerList := fun k => fromSignal P.L i (lowData a P.L i (s k) (ε k))
def upperList := fun k => fromSignal P.L i (highData a P.L i (s k) (ε k))

def estimatedHeat (t : ℝ) := asHeat i t (predictHeat P a i s ε)
def estimatedWork (t : ℝ) := asWork P i t (predictWork P a i s ε)
def totalRadius (t : ℝ) := multiplier i t * exactRadius P a i s ε

theorem extent_of_totals (t : ℝ) :
    combined t (upperList P a i s ε)-combined t (lowerList P a i s ε) =
      2 * totalRadius P a i s ε t := by
  rw [combined_gap P i]
  simp only [upperList,lowerList,output_left,totalRadius,exactRadius,jointRadius,
    ←Finset.sum_div]
  ring


variable (hc : Continuous P.b) (hr : r^2=1) (ht : t₀ < t₁)
    (hj : Icc t₀ t₁ ⊆ times a) (hb : OpenRect B)
include hc hr ht hj hb

variable (hy : t ∈ times a)
include hy

theorem total_bound {p : Fin n → ℝ} (hp : possible P a ξ B r i s ε t₀ t₁ p) :
    totalError t (estimatedHeat P a i s ε t) (estimatedWork P a i s ε t) p ≤
      totalRadius P a i s ε t :=
  (scale_bound P i t hy.1 _ _ p).trans (mul_le_mul_of_nonneg_left
    (uniform_bound P a ξ B r i s ε hc hr ht hj hb hp) (multiplier_nonneg i t hy.1))

theorem record_bound {T : Train a} {p : Fin n → ℝ} (hT : T.points=List.ofFn p)
    (he : ∀ k : Fin n, |s k-signal P T ξ B r t₀ t₁ i .internal k.val| ≤ ε k)
    (z : ℝ) :
    |estimatedHeat P a i s ε t - readShock P.D P.b z P.α P.L P.hL T t| +
      |estimatedWork P a i s ε t - readWork P.D P.b z P.α P.L P.hL T t| ≤
        totalRadius P a i s ε t := by
  rw [physical_heat P hT hy,physical_work P hT hy]
  exact total_bound P a ξ B r i s ε hc hr ht hj hb hy ⟨T,hT,he⟩

theorem total_minimax (h : ∀ k, compatible a P.L i (s k) (ε k)) :
    IsLeast {R : ℝ | ∃ H W : ℝ, ∀ p, possible P a ξ B r i s ε t₀ t₁ p →
      totalError t H W p ≤ R} (totalRadius P a i s ε t) := by
  refine ⟨⟨_,_,fun _ hp => total_bound P a ξ B r i s ε hc hr ht hj hb hy hp⟩,?_⟩
  rintro R ⟨H,W,hR⟩
  have hlo := hR (lowerList P a i s ε)
    ((possible_iff P a ξ B r i s ε hc hr ht hj hb _).mpr fun k =>
      feasible_decode a P.L i _ _ (left_mem_Icc.mpr (h k)))
  have hhi := hR (upperList P a i s ε)
    ((possible_iff P a ξ B r i s ε hc hr ht hj hb _).mpr fun k =>
      feasible_decode a P.L i _ _ (right_mem_Icc.mpr (h k)))
  have hg := two_extremes t H W (lowerList P a i s ε) (upperList P a i s ε)
  rw [extent_of_totals] at hg
  linarith

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.extent_of_totals
#print axioms Kasumi.BuriedWeak.total_bound
#print axioms Kasumi.BuriedWeak.record_bound
#print axioms Kasumi.BuriedWeak.total_minimax
