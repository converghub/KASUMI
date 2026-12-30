import ImpactArmour
import ImpactFiberCoercive

/-! The only way to avoid the reinforcement is to follow the tangent
space of the two-parameter family of material metrics. In this kernel
the potentially negative shear term has a fixed nonnegative sign. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled Finset PhaseAffine CrystalStability

theorem penalty_nonneg {k : ℝ} (hk : 0 ≤ k) (J G : ℝ) (a b : Vec) :
    0 ≤ penalty k J G a b := mul_nonneg hk (square_nonneg _)

theorem penalty_zero {k J G : ℝ} {a b : Vec} (hk : 0 < k)
    (hz : penalty k J G a b = 0) : tangent J G a b = 0 := by
  let D := tangent J G a b
  have h : contract D D = 0 := (mul_eq_zero.mp hz).resolve_left hk.ne'
  have hi := (sum_eq_zero_iff_of_nonneg (s:=univ)
    (f:=fun i => ∑ j, D i j * D i j)
    (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)).mp h
  funext i j
  have hij := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun j => D i j * D i j)
    (fun _ _ => mul_self_nonneg _)).mp (hi i (mem_univ _)) j (mem_univ _)
  exact mul_self_eq_zero.mp hij

theorem kernel_sign {J G : ℝ} {a b : Vec} (hJ : 0 < J) (ha : a ≠ 0)
    (hz : tangent J G a b = 0) : 0 ≤ 2*G*(dot a a * b 1 * b 2) := by
  by_cases hb : b 2 = 0
  · simp [hb]
  have hD : crossRate (tilt J G) a b =
      targetRate J G (jacRate (tilt J G) a b) (crossRate (tilt J G) a b 1 2) :=
    sub_eq_zero.mp hz
  have eq (i j : Axis) := congrFun (congrFun hD i) j
  have h₂ : a 2 = 0 := by
    have h := eq 2 2
    simp [crossRate,pulled,tilt,targetRate,Fin.sum_univ_three] at h
    exact h.resolve_right hb
  have h₁ : a 1 ≠ 0 := by
    intro he
    have h := eq 0 2
    simp [crossRate,pulled,tilt,targetRate,Fin.sum_univ_three,h₂] at h
    have h₀ : a 0 = 0 := (h.resolve_right hb).resolve_left hJ.ne'
    apply ha
    funext i
    fin_cases i <;> assumption
  have he : b 1 = G * b 2 := by
    have h := eq 1 1
    simp [crossRate,pulled,tilt,targetRate,Fin.sum_univ_three,h₂] at h
    apply mul_left_cancel₀ h₁
    linarith only [h]
  rw [he]
  linarith only [mul_nonneg (norm_sq_positive ha).le (sq_nonneg (G * b 2))]

theorem kernel_detects {J G : ℝ} {a b : Vec} (hJ : 0 < J) (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : tangent J G a b = 0) :
    crossRate (tilt J G) a b 1 2 ≠ 0 ∨ jacRate (tilt J G) a b ≠ 0 := by
  by_contra! he
  have hF : 0 < jac (tilt J G) := (tilt_jac J G).symm ▸ hJ
  obtain ⟨i,j,hij⟩ := shear_detects (ν:=0) hF ha hb he.2
  have ht : targetRate J G 0 0 = 0 := by
    funext p q
    fin_cases p <;> fin_cases q <;> simp [targetRate]
  delta tangent at hz
  simp only [he.1,he.2,ht,sub_zero] at hz
  apply hij
  simpa only [linearStrain,he.2,mul_zero,zero_mul,sub_zero,crossRate] using
    congrFun (congrFun hz i) j

theorem kernel_positive {k K J G : ℝ} {a b : Vec} (hk : 0 < k) (hK : 0 < K)
    (hJ : 0 < J) (ha : a ≠ 0) (hb : b ≠ 0) (hz : penalty k J G a b = 0) :
    0 < bare k K J G a b := by
  have ht := penalty_zero hk hz
  have hs := kernel_sign hJ ha ht
  rcases kernel_detects hJ ha hb ht with h | h
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hk (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) hs))
      (mul_nonneg hK.le (sq_nonneg _))
  exact add_pos_of_nonneg_of_pos (mul_nonneg hk.le (add_nonneg (sq_nonneg _) hs))
    (mul_pos hK (sq_pos_of_ne_zero h))

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.penalty_nonneg
#print axioms Kasumi.Impact.Atlas.Rail.Armour.penalty_zero
#print axioms Kasumi.Impact.Atlas.Rail.Armour.kernel_sign
#print axioms Kasumi.Impact.Atlas.Rail.Armour.kernel_detects
#print axioms Kasumi.Impact.Atlas.Rail.Armour.kernel_positive
