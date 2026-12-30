import ImpactArmourKernel

/-! Directions are normalized in the Euclidean metric of the acoustic
form. The homogeneous estimate below includes the zero polarization and
zero normal, which also occur in variations of entropy alone. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled Finset PhaseAffine CrystalStability

def directions : Set Vec := {a | dot a a = 1}

theorem directions_compact : IsCompact directions := by
  have h : Continuous (fun a : Vec => dot a a) := by
    exact continuous_finset_sum univ fun i _ => (continuous_apply i).mul (continuous_apply i)
  apply (isCompact_Icc (a:=(-1:Vec)) (b:=1)).of_isClosed_subset
    (isClosed_eq h continuous_const)
  intro a ha
  have hb (i : Axis) : |a i| ≤ 1 := by
    rw [←sq_le_one_iff_abs_le_one,←show dot a a = 1 from ha,sq]
    exact single_le_sum (f:=fun j => a j * a j) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  exact ⟨fun i => (abs_le.mp (hb i)).1,fun i => (abs_le.mp (hb i)).2⟩

theorem direction_ne {a : Vec} (ha : a ∈ directions) : a ≠ 0 := by
  intro he
  simp [directions,he,dot] at ha

theorem dot_smul (r : ℝ) (a : Vec) : dot (r • a) (r • a) = r^2 * dot a a := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem resolve_direction (a : Vec) : ∃ (r : ℝ) (u : Vec), u ∈ directions ∧ a = r • u := by
  by_cases ha : a = 0
  · exact ⟨0,bendAxis,by simp [directions,dot,bendAxis,Fin.sum_univ_three],by simp [ha]⟩
  have hp := norm_sq_positive ha
  refine ⟨√(dot a a),(√(dot a a))⁻¹ • a,?_,?_⟩
  · change dot _ _ = 1
    rw [dot_smul,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne',one_smul]

theorem form_smul (w k K J G r s : ℝ) (a b : Vec) :
    form w k K J G (r • a) (s • b) = (r*s)^2 * form w k K J G a b := by
  let F := tilt J G
  have hj : jacRate F (r • a) (s • b) = (r*s) * jacRate F a b := by
    simp only [jacRate,contract,outer,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hp (i : Axis) : pulled F (r • a) i = r * pulled F a i := by
    simp only [pulled,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun m _ => by ring
  have hc (i j : Axis) : crossRate F (r • a) (s • b) i j = (r*s) * crossRate F a b i j := by
    simp only [crossRate,hp,Pi.smul_apply,smul_eq_mul]
    ring
  have ht (i j : Axis) :
      tangent J G (r • a) (s • b) i j = (r*s) * tangent J G a b i j := by
    delta tangent
    simp only [Pi.sub_apply,show tilt J G = F from rfl,hc,hj]
    fin_cases i <;> fin_cases j <;> simp [targetRate] <;> ring
  have hq : penalty k J G (r • a) (s • b) = (r*s)^2 * penalty k J G a b := by
    simp only [penalty,contract,ht,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [form,bare,hq,show tilt J G = F from rfl,hc,hj,dot_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem extend_bound {w k K J G m : ℝ}
    (h : ∀ a ∈ directions, ∀ b ∈ directions, m ≤ form w k K J G a b) (a b : Vec) :
    m * (dot a a * dot b b) ≤ form w k K J G a b := by
  obtain ⟨r,u,hu,rfl⟩ := resolve_direction a
  obtain ⟨s,v,hv,rfl⟩ := resolve_direction b
  rw [form_smul,dot_smul,dot_smul,show dot u u = 1 from hu,show dot v v = 1 from hv,
    mul_one,mul_one,←mul_pow,mul_comm m]
  exact mul_le_mul_of_nonneg_left (h _ hu _ hv) (sq_nonneg _)

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.directions_compact
#print axioms Kasumi.Impact.Atlas.Rail.Armour.direction_ne
#print axioms Kasumi.Impact.Atlas.Rail.Armour.dot_smul
#print axioms Kasumi.Impact.Atlas.Rail.Armour.resolve_direction
#print axioms Kasumi.Impact.Atlas.Rail.Armour.form_smul
#print axioms Kasumi.Impact.Atlas.Rail.Armour.extend_bound
