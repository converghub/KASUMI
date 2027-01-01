import transmission_front
import release_bounds

/-! Material data and a reflected water shock. All speeds here are
measured in the reference coordinate, in the frame of the resting water. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def air : Medium := ⟨1,0,by norm_num,le_rfl,by norm_num⟩
def water : Medium := ⟨4,0,by norm_num,le_rfl,by norm_num⟩
def solid : Medium := ⟨2,3,by norm_num,by norm_num,le_rfl⟩

def gasState : Trace := ⟨air,1,0⟩
def lake : Trace := ⟨water,1,0⟩
def far : Trace := ⟨solid,P x,U⟩

theorem law (a : ℝ) : pressure solid a = P a := by
  norm_num [solid,pressure,P]

theorem load {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) : 1 ≤ P a := by
  rw [← law,← prestress solid]
  exact (falling solid).antitoneOn ha ⟨zero_lt_one,le_rfl⟩ ha.2

theorem recovered {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) : J solid (P a) = a := by
  have h := stretch_spec solid (load ha)
  exact (falling solid).injOn h.1 ha (h.2.trans (law a).symm)

theorem water_J {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) : J water (P a) = liquid a := by
  obtain ⟨⟨hp,_⟩,he⟩ := stretch_spec water (load ha)
  have hj : 1/(J water (P a))^2 = P a := by simpa [pressure,water] using he
  unfold liquid
  rw [show 1/P a = (J water (P a))^2 from by nth_rw 1 [← hj]; rw [one_div_one_div],
    Real.sqrt_sq hp.le]

theorem water_jump {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) :
    jump water 1 (P a) = D a := by
  rw [jump,J_base,water_J ha]
  rfl

theorem post {z : ℝ} (hz : z ∈ Icc 0.978 0.982) : z ∈ Ioc (0:ℝ) 1 ∧ 1 < P z ∧ P z < 1.3 := by
  have h : z ∈ Ioc (0:ℝ) 1 := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have he := (falling solid) h (show 1 ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩)
    (by linarith only [hz.2])
  have hp := (falling solid).antitoneOn (show (0.978:ℝ) ∈ Ioc 0 1 by norm_num) h hz.1
  rw [prestress,law] at he
  rw [law,law] at hp
  exact ⟨h,he,hp.trans_lt (by norm_num [P])⟩

def cw (j : ℝ) := Real.sqrt (1 / (2*j^3))

theorem water_lax {p : ℝ} (hp : 1 < p) (hu : p < 1.3) :
    let j := J water p
    let v := speed water 1 p
    cw 1 < v ∧ v < cw j ∧ v < 1 := by
  obtain ⟨hs,hm,hf⟩ := rankine_hugoniot water le_rfl hp
  rw [J_base] at hm
  obtain ⟨⟨hj,_⟩,he⟩ := stretch_spec water hp.le
  have hj' : J water p < 1 :=
    (J_falls water (show (1:ℝ) ∈ Ici (1:ℝ) from le_refl (1:ℝ)) hp.le hp).trans_eq (J_base water)
  have e : 1/(J water p)^2 = p := by simpa [pressure,water] using he
  have eq := (div_eq_iff (pow_ne_zero 2 hj.ne')).mp e
  have lo : 0.85 < J water p := by
    nlinarith only [hj,eq,mul_lt_mul_of_pos_right hu (pow_pos hj 2)]
  have rho : water.rho = 4 := rfl
  rw [rho,← hm] at hf
  have hx : (speed water 1 p)^2 * (4*(J water p)^2) = 1+J water p := by
    apply mul_left_cancel₀ (sub_pos.mpr hj').ne'
    linear_combination (J water p)^2 * hf - eq
  dsimp only [cw]
  refine ⟨?_,?_,?_⟩
  · apply (Real.sqrt_lt' hs).mpr
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 4*(J water p)^2)
    nlinarith only [hx,hj',mul_pos hj (sub_pos.mpr hj')]
  · apply (Real.lt_sqrt hs.le).mpr
    rw [lt_div_iff₀ (by positivity)]
    have hjx := congrArg (fun a : ℝ => a * J water p) hx
    dsimp at hjx
    nlinarith only [hjx,
      mul_pos hj (sub_pos.mpr hj'),hj']
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ J water p by positivity)
    apply (abs_lt_of_sq_lt_sq' _ (by positivity)).2
    nlinarith only [hx,hj',lo,sq_nonneg (J water p-0.85)]

end Kasumi.Release
end
#print axioms Kasumi.Release.law
#print axioms Kasumi.Release.load
#print axioms Kasumi.Release.recovered
#print axioms Kasumi.Release.water_J
#print axioms Kasumi.Release.water_jump
#print axioms Kasumi.Release.post
#print axioms Kasumi.Release.water_lax
