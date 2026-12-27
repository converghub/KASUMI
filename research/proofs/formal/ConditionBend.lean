import ConditionBarriers

/-! Transfer a polynomial constraint along x ↦ x/(1+t x). Both original intervals are retained when testing for exact equality of the bent endpoints. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {l u : ℝ} {p : Pol} {ps qs : List Pol} {B : ℕ → Box ℚ}
variable {t a b : ℚ} {J : Box ℚ} {C : ℕ → Box ℚ}

def bend {F : Type*} [Field F] (t x : F) := x/(1+t*x)

def pull (t : ℚ) : Pol → Pol
  | [] => []
  | a::p => times [t,1] (plus (shift [a] p.length) (pull t p))

theorem bend_mono (ht : 0≤t) (hx : 0≤x) (hy : x≤y) : bend (t:ℝ) x≤bend (t:ℝ) y := by
  have hy₀ := hx.trans hy
  unfold bend
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem bend_cast (t a : ℚ) : (↑(bend t a):ℝ)=bend (t:ℝ) (a:ℝ) := by simp [bend]

theorem pulled (ht : 0≤t) (hx : 0≤x) (p : Pol) :
    E (pull t p) x=E p (bend (t:ℝ) x)*(1+t*x)^p.length := by
  induction p with
  | nil => simp [E,pull]
  | cons a p ih =>
    have hv : (1+(t:ℝ)*x)≠0 := by positivity
    rw [pull,Fiber.product,added,shifted,ih,E.eq_2 _ a p,List.length_cons,pow_succ]
    have hh : E [t,1] x=1+(t:ℝ)*x := by simp [E,add_comm]
    have ha : E [a] x=(a:ℝ) := by simp [E]
    have hb : bend (t:ℝ) x ^ p.length*(1+t*x)^p.length=x^p.length := by
      rw [←mul_pow,bend,div_mul_cancel₀ _ hv]
    rw [hh,ha]
    linear_combination -(1+t*x)*(a:ℝ)*hb

theorem pulled_zero (ht : 0≤t) (hx : 0≤x) :
    E (pull t p) x=0 ↔ E p (bend (t:ℝ) x)=0 := by
  rw [pulled ht hx,mul_eq_zero,or_iff_left (by positivity)]

theorem pulled_zeros (ht : 0≤t) (hx : 0≤x) :
    Zeros (ps.map (pull t)) x ↔ Zeros ps (bend (t:ℝ) x) := by
  simp only [Zeros,List.forall_mem_map,pulled_zero ht hx]

def hull (t : ℚ) (I J : Box ℚ) := (min I.1 (bend t J.1),max I.2 (bend t J.2))

theorem hull_left (t : ℚ) (J : Box ℚ) (hx : x∈interval I) : x∈interval (hull t I J) := by
  simp only [hull,interval,Set.mem_Icc,Rat.cast_min,Rat.cast_max]
  exact ⟨(min_le_left ..).trans hx.1,hx.2.trans (le_max_left ..)⟩

theorem hull_right (ht : 0≤t) (h₀ : 0≤J.1) (I : Box ℚ) (hx : x∈interval J) :
    bend (t:ℝ) x∈interval (hull t I J) := by
  simp only [hull,interval,Set.mem_Icc,Rat.cast_min,Rat.cast_max,bend_cast]
  have hh : (0:ℝ)≤J.1 := by exact_mod_cast h₀
  exact ⟨(min_le_right ..).trans (bend_mono ht hh hx.1),
    (bend_mono ht (hh.trans hx.1) hx.2).trans (le_max_right ..)⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.bend_mono
#print axioms Kasumi.Condition.bend_cast
#print axioms Kasumi.Condition.pulled
#print axioms Kasumi.Condition.pulled_zero
#print axioms Kasumi.Condition.pulled_zeros
#print axioms Kasumi.Condition.hull_left
#print axioms Kasumi.Condition.hull_right
