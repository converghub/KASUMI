import PressureExactIrrational

/-! An exact two-cell family with a floating zero-storage endpoint. The loss identity determines both the maximum and the unique parameter. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork
variable (p q : ℚ)

def two : Data (Fin 2) (Fin 1) where
  src _ := 0
  dst _ := 1
  w _ := 1
  s₀ _ := 0
  s₁ _ := 1
  u _ := 1
  p i := if i=0 then p else q
  f _ := 0
  pos _ := one_pos
  nn₀ _ := le_rfl
  nn₁ _ := zero_le_one

def twoPressure (t : ℝ) : Vec (Fin 2) :=
  fun i => if i=0 then -(1/(2+t)) else 1/(2+t)

variable {t : ℝ} (ht : t ∈ Domain)

theorem two_exact :
    Solves (interpolate (first (two p q)) (last (two p q)) ht)
      (embed (two p q).u) (twoPressure t) := by
  have hd : 0 < 2+t := by linarith only [ht.1]
  unfold Solves
  rw [applyA]
  funext i
  rw [Pi.add_apply,net,mem_S,net,Fintype.sum_unique,Fintype.sum_unique,mem_J,grad]
  fin_cases i <;>
    simp [degreeWeight,interpolate,first,last,two,embed,twoPressure,convex_value] <;>
    field_simp <;> ring

include ht

theorem two_value :
    objective (two p q) t = 1/2-t*((p:ℝ)^2+(q:ℝ)^2)/2-1/(2+t) := by
  rw [objective,evaluated _ _ _ _ _ ht (two_exact p q ht),work_eqn _ _ _ _ (two_exact p q ht)]
  simp only [sqN,bil_sum,dot_sum,net,Fintype.sum_unique,Fin.sum_univ_two]
  simp [R,degreeWeight,interpolate,first,last,two,embed,twoPressure,convex_value]
  ring

theorem two_loss {x : ℝ} (hx : x ∈ Domain)
    (h : ((p:ℝ)^2+(q:ℝ)^2)/2=1/(2+x)^2) :
    objective (two p q) x - objective (two p q) t =
      (t-x)^2/((2+x)^2*(2+t)) := by
  have hd : 0 < 2+t := by linarith only [ht.1]
  have he : 0 < 2+x := by linarith only [hx.1]
  rw [two_value p q ht,two_value p q hx,mul_div_assoc,mul_div_assoc,h]
  field_simp
  ring

theorem two_max (h : ((p:ℝ)^2+(q:ℝ)^2)/2=1/(2+t)^2) :
    PeakAt (objective (two p q)) t ∧
    (∀ x ∈ Domain, PeakAt (objective (two p q)) x → x=t) ∧
    objective (two p q) t=t^2/(2*(2+t)^2) := by
  have hd : 0 < 2+t := by linarith only [ht.1]
  refine ⟨fun x hx => sub_nonneg.mp ?_,fun x hx hp => ?_,?_⟩
  · rw [two_loss _ _ hx ht h]
    have he : 0 < 2+x := by linarith only [hx.1]
    positivity
  · by_contra he
    have hv : 0 < 2+x := by linarith only [hx.1]
    have hp' := sub_nonpos.mpr (hp t ht)
    rw [two_loss _ _ hx ht h] at hp'
    exact (not_lt.mpr hp') (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (by positivity))
  rw [two_value p q ht,mul_div_assoc,h]
  field_simp
  ring

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.two_exact
#print axioms Kasumi.PressureExact.two_value
#print axioms Kasumi.PressureExact.two_loss
#print axioms Kasumi.PressureExact.two_max
