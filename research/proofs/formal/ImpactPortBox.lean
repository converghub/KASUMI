import ImpactPortMixed
import ImpactMeasureProbe

/-! For any finite linear decoder and any physical observation space containing a relative box around a reading, the output radii of independent input intervals are componentwise minimax. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Envelope.Observation (decomposition)
variable {I J S : Type*} [Fintype I]
variable (M : (I → ℝ) →ₗ[ℝ] J → ℝ) (d : I → ℝ)

def margin (i : J) := ∑ k, |M (Pi.basisFun ℝ I k) i| * d k

theorem matrix_estimate {x y : I → ℝ} (hxy : ∀ k, |x k-y k| ≤ d k) (i : J) :
    |M x i-M y i| ≤ margin M d i := by
  let q := (LinearMap.proj i).comp M
  have he : M x i-M y i = q (x-y) := (map_sub q x y).symm
  rw [he,decomposition]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hxy _) (abs_nonneg _)

theorem vertex (hd : 0 ≤ d) (i : J) :
    ∃ z : I → ℝ, (∀ k, |z k| = d k) ∧ M z i = margin M d i := by
  let q := (LinearMap.proj i).comp M
  let z := fun k => if q (Pi.basisFun ℝ I k) < 0 then -d k else d k
  refine ⟨z,fun k => ?_,?_⟩
  · dsimp only [z]
    split <;> simp [abs_of_nonneg (show 0 ≤ d k from hd k)]
  change q z = _
  rw [decomposition]
  refine Finset.sum_congr rfl fun k _ => ?_
  change q _ * z k = |q (Pi.basisFun ℝ I k)| * d k
  dsimp only [z]
  split
  · rename_i h
    rw [abs_of_neg h]
    ring
  rename_i h
  rw [abs_of_nonneg (not_lt.mp h)]

def risk (source : S → I → ℝ) (target : S → J → ℝ) (d : I → ℝ)
    (F : (I → ℝ) → J → ℝ) (b : J → ℝ) :=
  ∀ s y, (∀ k, |y k - source s k| ≤ d k) → ∀ i, |F y i-target s i| ≤ b i

omit [Fintype I] in
theorem two_states {source : S → I → ℝ} {target : S → J → ℝ} {F b}
    (he : ∀ s, M (source s) = target s) {y z : I → ℝ} (hz : ∀ i, |z i| = d i)
    (hp : y+z ∈ Set.range source) (hn : y-z ∈ Set.range source)
    (h : risk source target d F b) (i : J) : |M z i| ≤ b i := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hn
  have h₁ := h u y (fun k => by rw [hu,Pi.add_apply,sub_add_cancel_left,abs_neg,hz]) i
  have h₂ := h v y (fun k => by rw [hv,Pi.sub_apply,sub_sub_cancel,hz]) i
  rw [←he u,hu,map_add,Pi.add_apply,abs_le] at h₁
  rw [←he v,hv,map_sub,Pi.sub_apply,abs_le] at h₂
  exact abs_le.mpr (by constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2])

theorem sharp_box {source : S → I → ℝ} {target : S → J → ℝ}
    (he : ∀ s, M (source s) = target s)
    {y : I → ℝ} (hy : ∀ z, (∀ i, |z i-y i| ≤ d i) → z ∈ Set.range source)
    (hd : 0 ≤ d) (b : J → ℝ) :
    (∃ F, risk source target d F b) ↔ margin M d ≤ b := by
  constructor
  · rintro ⟨F,h⟩ i
    obtain ⟨z,hz,hv⟩ := vertex M d hd i
    have hp := hy (y+z) fun k => by rw [Pi.add_apply,add_sub_cancel_left,hz]
    have hn := hy (y-z) fun k => by rw [Pi.sub_apply,sub_right_comm,sub_self,zero_sub,abs_neg,hz]
    rw [←hv]
    exact (le_abs_self _).trans (two_states M d he hz hp hn h i)
  intro hb
  refine ⟨M,fun s x hx i => ?_⟩
  rw [←he s]
  exact (matrix_estimate M d hx i).trans (hb i)

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.matrix_estimate
#print axioms Kasumi.Impact.Port.vertex
#print axioms Kasumi.Impact.Port.two_states
#print axioms Kasumi.Impact.Port.sharp_box
