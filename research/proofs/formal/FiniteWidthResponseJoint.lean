import FiniteWidthResponseMinimax

/-! The improved pressure criterion is necessary and sufficient for the stated scalar estimators. It is sufficient for a six-component estimate under the original shock-history hypotheses. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Kasumi.BuriedFV
variable {a : Range} {J : List ℝ}

def radius {K : Type} [_root_.Field K] (n : ℕ) (d : K) := amount n (2*d)/2
def adjustment {K : Type} [_root_.Field K] (n : ℕ) (d : K) := d*(1-2*d)^n

theorem radius_exact (n : ℕ) (d : ℝ) : radius n d=(Lobe.lip n:ℝ)*adjustment n d := by
  rw [radius,amount,effective,adjustment]
  ring

theorem radius_pos (hd : 2*d∈Ioo (0:ℝ) 1) (n : ℕ) : 0<radius n d :=
  half_pos (amount_pos hd n)

theorem response_target (hn : 1≤n) (hm : 0<m) (hd : Eligible n (2*d)) (x : ℝ) :
    (∃ p R, Lobe.admissible n p ∧
      Responds n m d (fun _ => 0) p R (m*allowance (n+1) (n+1) x)) ↔
      adjustment n d≤Lobe.budget (n+1) x := by
  rw [←Lobe.divider,←radius_exact]
  constructor
  · intro h
    exact le_of_mul_le_mul_left ((centered_minimax hn hm hd).2 h) (by positivity : 0<(m:ℝ))
  intro h
  obtain ⟨p,R,hp,hu⟩ := (centered_minimax hn hm hd).1
  exact ⟨p,R,hp,fun U V H hl he hs =>
    (hu U V H hl he hs).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))⟩

variable (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

theorem feedback_history (T₀ : Train a) (n : ℕ) (V : List ℝ) (p : ℝ[X]) (R : List ℝ → ℝ) :
    feedback n p R (Lobe.observations (history D₀ g₀ y₀ α L hL T₀ n)) V=
    feedback n p R (powers (Lobe.units T₀)) V := by
  unfold feedback Lobe.lowerSum
  exact congrArg (_-·) (Finset.sum_congr rfl fun j hj =>
    congrArg (_*·) (Lobe.normalized D₀ g₀ y₀ α L hL T₀ (Nat.le_of_lt_succ (mem_range.mp hj))))

theorem centered_transfer (ha : a.lo<a.hi) (hn : 1≤n) (hs : Schedule a J)
    (hd : Eligible n (2*d)) (hr : oneRadius a (n+1) (n+1) 0 (radius n d) J.sum≤r) :
    Lobe.solves D₀ g₀ y₀ α L hL a n J d r := by
  refine Lobe.transfer D₀ g₀ y₀ α L hL ha hn (by omega) hs (radius_pos hd.1 n).le
    (fun u V => feedback n (design n (2*d)) (centered n d) (Lobe.observations u) V) ?_ hr
  intro T₀ V hl h
  dsimp only
  rw [feedback_history]
  have hu := additive_response (design_monic hn hd.1) (response_formula hn hd) h
    (H:=powers (Lobe.units T₀)) (E:=fun _ => 0) (by simp)
  simpa [Lobe.surcharge,Lobe.units,hl,radius,centered] using hu

theorem centered_reference_free (hn : 1≤n) (hs : Schedule a J) (ht : 0<J.sum)
    (hv : Admits a v) (hy : v<a.hi) (hd : Eligible n (2*d))
    (h : adjustment n d≤Lobe.budget (n+1) (percent a v)) :
    Lobe.solves D₀ g₀ y₀ α L hL a n J d (rateGoal a (n+1) J.sum v) := by
  refine centered_transfer D₀ g₀ y₀ α L hL (hv.1.trans_lt hy) hn hs hd ?_
  rw [radius_exact]
  have he : 0≤adjustment n d := by
    rw [adjustment]
    exact mul_nonneg (by linarith only [hd.1.1]) (pow_nonneg (sub_nonneg.mpr hd.1.2.le) _)
  exact (Lobe.rule hn he ht hv hy).mpr h

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.radius_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.radius_pos
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.response_target
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.feedback_history
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_transfer
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_reference_free
