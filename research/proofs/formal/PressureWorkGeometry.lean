import PressureWorkProducts

noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (x y : Joint V E)

theorem square_add : square g (x+y) = square g x + 2*pair g x y + square g y := by
  simp only [square,map_add,LinearMap.add_apply,pair_comm g y x]
  ring

theorem square_sub : square g (x-y) = square g x - 2*pair g x y + square g y := by
  simp only [square,map_sub,LinearMap.sub_apply,pair_comm g y x]
  ring

theorem square_diff : square g (x-y) = square g (y-x) := by
  rw [square_sub,square_sub,pair_comm g x y]
  ring

theorem square_scalar (r : ℝ) : square g (r • x) = r^2*square g x := by
  simp only [square,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem square_mix (r : ℝ) :
    square g (convex r x y) =
      (1-r)*square g x+r*square g y-r*(1-r)*square g (x-y) := by
  rw [convex,square_add,square_scalar,square_scalar,square_sub]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem square_null : square g x=0 ↔ x.1=0 ∧ S g x.2=0 := by
  rw [squares]
  have h₁ := sq_nonnegative x.1 (R_nn g)
  have h₂ := sq_nonnegative x.2 g.nn
  constructor
  · intro hz
    constructor
    · by_contra hn
      linarith only [hz,h₂,sq_pos _ _ (R_pos g) hn]
    funext i
    exact (null_iff x.2 g.nn).mp (by linarith) i
  rintro ⟨ha,hb⟩
  rw [ha,sq_origin,zero_add,null_iff x.2 g.nn]
  exact fun i => congrFun hb i

theorem pairing_zero (h : square g x=0) : pair g x y = 0 := by
  obtain ⟨ha,hb⟩ := (square_null g x).mp h
  unfold S at hb
  rw [pair_apply,ha,map_zero,LinearMap.zero_apply,zero_add,
    commute g.s,←diag_dot,hb,map_zero]

theorem schwarz_sq : (pair g x y)^2 ≤ square g x * square g y := by
  rcases (positive g x).eq_or_lt with hz|hp
  · rw [pairing_zero g _ _ hz.symm,←hz,zero_mul]; norm_num
  let r := pair g x y / square g x
  have hn := positive g (y-r • x)
  rw [square_sub,square_scalar,map_smul,smul_eq_mul,pair_comm g y x] at hn
  have he : r * square g x = pair g x y := div_mul_cancel₀ _ hp.ne'
  rw [←he] at hn ⊢
  nlinarith only [mul_nonneg hn hp.le]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.square_add
#print axioms Kasumi.PressureWork.square_sub
#print axioms Kasumi.PressureWork.square_diff
#print axioms Kasumi.PressureWork.square_scalar
#print axioms Kasumi.PressureWork.square_mix
#print axioms Kasumi.PressureWork.square_null
#print axioms Kasumi.PressureWork.pairing_zero
#print axioms Kasumi.PressureWork.schwarz_sq
