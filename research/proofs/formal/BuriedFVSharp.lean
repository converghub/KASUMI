import BuriedFVOrder

/-! Uniform lower estimate for the least dissipative discrete treatment. The pressure interval may have nonzero width, and neither the number of time steps nor their ratios enter the constant. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

def actual (p t : ℝ) := 4*(p+3)*t
def lowerRate (x : ℝ) :=
  2*kappa*(1/(7+3*x))^2 / ((4+x)*(1+4*x)^2)

theorem implicit_whole (w : Schedule a H) : (1+scale a H.sum)*gain a implicitStep H ≤ 1 := by
  induction H with
  | nil => simp [gain,scale]
  | cons h J ih =>
    have hl := earlier w
    have hp := scale_nonneg a (entry w List.mem_cons_self).1
    have ht := scale_nonneg a (allowed_time hl).1
    have hb := (exp_pos _).le.trans (envelope hl).backward
    have hh : 0 < 1+scale a h := by positivity
    rw [gain_cons,List.sum_cons,scale_add,damping]
    apply le_of_mul_le_mul_left _ hh
    have he : (1+scale a h)* (1+(scale a h+scale a J.sum)) *
          (1/(1+scale a h)*gain a implicitStep J) =
        (1+(scale a h+scale a J.sum))*gain a implicitStep J := by
      field_simp
      ring
    rw [←mul_assoc,he]
    linarith only [mul_le_mul_of_nonneg_left (ih hl) hh.le,mul_nonneg (mul_nonneg hp ht) hb]

theorem whole_lower (w : Schedule a H) :
    cap a H.sum ≤ changeU a implicitStep H*(1+scale a H.sum)^2 := by
  have hv := (exp_pos _).le.trans (envelope w).backward
  have hs := scale_nonneg a (allowed_time w).1
  have he : 0 ≤ (1+scale a H.sum)*gain a implicitStep H := by positivity
  have ht := pow_le_pow_left₀ he (implicit_whole w) 2
  have hn : 2*scale a H.sum ≤ (1-(gain a implicitStep H)^2)*(1+scale a H.sum)^2 := by
    linarith only [ht,sq_nonneg (scale a H.sum)]
  rw [scaled_cap,changeU,heat,mul_pow]
  have hn' := mul_le_mul_of_nonneg_left hn (show 0 ≤ 4*density a*seed a^2 by
    have hh := density_pos a; positivity)
  linarith only [hn']

theorem near_limit (a : Range) : window a ≤ a.hi-1 := by
  have hh := sub_pos.mpr a.strong
  have hp := zero_lt_one.trans a.strong
  have he : window a = (a.lo-1)/(16*(3*a.lo+1)) := by
    unfold window speed
    field_simp
    ring
  rw [he]
  apply le_trans _ (sub_le_sub_right a.valid 1)
  exact div_le_self hh.le (by linarith)

theorem seed_limit (a : Range) : seed a = 1/(7+3*(a.hi-1)) := by
  unfold seed load Buried.guard
  ring_nf

theorem family_lower (w : Schedule a H) (u : Admits a p) :
    lowerRate (a.hi-1)*actual p H.sum ≤ changeU a implicitStep H := by
  let x := a.hi-1
  have hx : 0 < x := sub_pos.mpr (a.strong.trans_le a.valid)
  have ht := (allowed_time w).1
  have hh : 0 ≤ changeU a implicitStep H := by
    have hc := heat_nonneg (advance_path (initial a) (accepts implicitStep w))
    rwa [run_gain] at hc
  have hb : 1+scale a H.sum ≤ 1+4*x := by
    have hv : scale a H.sum = kappa/density a*H.sum := by unfold scale; ring
    rw [hv]
    change _ ≤ 1+4*(a.hi-1)
    linarith only [mul_le_mul_of_nonneg_right (scale_prop a).le ht,w.finish,near_limit a]
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ 1+scale a H.sum by have hv := scale_nonneg a ht; positivity) hb 2) hh
  have he := mul_le_mul_of_nonneg_left ((whole_lower w).trans hm)
    (show 0 ≤ 4+x by positivity)
  have ha : p+3 ≤ 4+x := by unfold x; linarith only [u.2]
  have hu := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ cap a H.sum by unfold cap; have hv := kappa_pos; positivity)
  change lowerRate x*actual p H.sum ≤ _
  unfold lowerRate actual
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hf : 1/(7+3*x) = seed a := (seed_limit a).symm
  rw [hf]
  unfold cap at hu he
  linarith only [hu,he]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.implicit_whole
#print axioms Kasumi.BuriedFV.whole_lower
#print axioms Kasumi.BuriedFV.near_limit
#print axioms Kasumi.BuriedFV.seed_limit
#print axioms Kasumi.BuriedFV.family_lower
