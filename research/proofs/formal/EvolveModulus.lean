import EvolveStability
import Mathlib.Tactic.LinearCombination

/-! Both data sets select unique trajectories. Compare energies on
the physical domain using only the initial gas discrepancy. -/
noncomputable section
namespace Kasumi.Evolve
open Set Coupled General General.Thermal

theorem trace_modulus {a b k d t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 ≤ k) (h1 : k ≤ 1) (ht : 0 ≤ t) (he : |k*a^2 - k*b^2| ≤ d) :
    |k*(t+a)^2 - k*(t+b)^2| ≤ d + 2*t*Real.sqrt d := by
  have hs : |k*(a-b)|^2 ≤ d := by
    have hl : |k*(a-b)| ≤ a+b := by
      rw [abs_mul,abs_of_nonneg hk]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans
        (by rw [abs_le]; constructor <;> linarith)
    rw [sq]
    apply (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans
    rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_mul,
      show k*(a-b)*(a+b) = k*a^2 - k*b^2 by ring]
    exact he
  rw [show k*(t+a)^2 - k*(t+b)^2 = k*a^2 - k*b^2 + (2*t)*(k*(a-b)) by ring]
  refine (abs_add_le _ _).trans (add_le_add he ?_)
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hs) hn

theorem continuous_dependence {p q : State} {u v : Scalar} (hu : Schedule u) (hv : Schedule v)
    (cu : seedDense u) (cv : seedDense v) (hp : Seeded u p) (hq : Seeded v q)
    {δ : ℝ} (he : ∀ z ∈ box, z 0 = 0 → |gas p z - gas q z| ≤ δ) (i : Axis)
    {x : X} (hx : x ∈ box) :
    |(p.field () i).e x - (q.field () i).e x| ≤ δ + 2 * x 0 * Real.sqrt δ := by
  have hm := line_box hx (left_mem_Icc.mpr zero_le_one)
  have h0 := he _ hm rfl
  unfold gas at h0
  rw [← sub_sub_sub_cancel_right _ _ (1:ℝ)] at h0
  change |increment p (line x 0) - increment q (line x 0)| ≤ δ at h0
  rw [initial_value hp hm rfl,initial_value hq hm rfl,beta_line,hu.spatial,hv.spatial] at h0
  rw [seeded_form hp hx,seeded_form hq hx,determined_seed hu cu hp hx,
    determined_seed hv cv hq hx,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (direction_limit i)).trans
    (trace_modulus (hu.nonneg _ hx) (hv.nonneg _ hx) (beta_bounds hx).1
      (beta_bounds hx).2 hx.1 h0)

/-- Constant seeds approach the degenerate trace. They realize the
limiting modulus at the centre while both solutions remain unique. -/
theorem near_sharp {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    let c := Real.sqrt (a^2 + b)
    let p := firstBranch (fun _ => c)
    let q := firstBranch (fun _ => a)
    (∀ x ∈ box, x 0 = 0 → |gas p x - gas q x| ≤ b) ∧
    gas p (Thermal.center t) - gas q (Thermal.center t) ≥
      b + 2 * t * Real.sqrt b - 2 * t * a := by
  intro c p q
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have he : c^2 = a^2 + b := Real.sq_sqrt (by positivity)
  have hm : Real.sqrt b ≤ c := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have formula (x : X) (h : 0 ≤ x 0) :
      gas p x - gas q x = beta x * (b + 2 * x 0 * (c-a)) := by
    simp [gas,p,q,firstBranch,lift,liftField,deposit,direction,start,
      max_eq_left (add_nonneg h hc),max_eq_left (add_nonneg h ha.le)]
    linear_combination beta x * he
  constructor
  · intro x hx hz
    rw [formula x hx.1,hz]
    simpa [abs_of_nonneg (beta_bounds hx).1, abs_of_pos hb, abs_mul] using
      (mul_le_of_le_one_left hb.le (beta_bounds hx).2)
  · have et : Thermal.center t 0 = t := by simp [Thermal.center]
    rw [formula _ (ht.trans_eq et.symm),et,beta_center]
    nlinarith [mul_le_mul_of_nonneg_left hm ht]

end Kasumi.Evolve
#print axioms Kasumi.Evolve.trace_modulus
#print axioms Kasumi.Evolve.continuous_dependence
#print axioms Kasumi.Evolve.near_sharp
