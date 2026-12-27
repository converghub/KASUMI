import ConditionExtrema

/-! Translate a polynomial by the rational left endpoint. This can certify a strict sign in a small interval even when unshifted derivative magnitudes are dominated by cancellation. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {l u : ℝ} {p : Pol} {ps qs : List Pol} {B : ℕ → Box ℚ}

def recenter (c : ℚ) : Pol → Pol
  | [] => []
  | a::p => plus [a] (times [1,c] (recenter c p))

def localized (p : Pol) (I : Box ℚ) :=
  let q := recenter I.1 p.reverse
  let J := ((0:ℚ),width I)
  bright q J || bright (scale (-1) q) J

theorem eval_append (p : Pol) (a : ℚ) (x : ℝ) : E (p++[a]) x=E p x*x+a := by
  induction p with
  | nil => simp [E]
  | cons b p ih => simp [E,ih,pow_succ];ring

theorem recentered (c : ℚ) (p : Pol) (x : ℝ) :
    E (recenter c p) x=E p.reverse (x+c) := by
  induction p with
  | nil => simp [recenter,E]
  | cons a p ih =>
    rw [recenter,added,Fiber.product,ih,List.reverse_cons,eval_append]
    simp [E]
    ring

theorem localized_sound (hc : localized p I=true) (hx : x∈interval I) : E p x≠0 := by
  have hh : x-I.1∈interval (0,width I) := by
    simp only [interval,Set.mem_Icc,width,Rat.cast_zero,Rat.cast_sub]
    exact ⟨sub_nonneg.mpr hx.1,sub_le_sub_right hx.2 _⟩
  have he : E (recenter I.1 p.reverse) (x-I.1)=E p x := by
    rw [recentered,List.reverse_reverse,sub_add_cancel]
  rw [←he]
  simp only [localized,Bool.or_eq_true] at hc
  rcases hc with h|h
  · exact (bright_pos h hh).ne'
  exact (show E (recenter I.1 p.reverse) (x-I.1)<0 by
    simpa [scaled] using bright_pos h hh).ne

end Kasumi.Condition
#print axioms Kasumi.Condition.eval_append
#print axioms Kasumi.Condition.recentered
#print axioms Kasumi.Condition.localized_sound
