import ImpactRelaxTrial

/-! The exact backward Euler trajectory retains too much relative kinetic
energy. A scalar consistency estimate and the dissipative recurrence
give a first-order bound uniform over the entire time horizon. -/
noncomputable section
namespace Kasumi.Impact.Relax
open Real Set

variable {u h : ℝ} {N : ℕ}

theorem exact_samples (u a h : ℝ) (n : ℕ) :
    decay u a (grid a h n) = u / (exp h)^n := by
  rw [decay,grid,show a-(a+n*h) = -(n*h) by ring,exp_neg,exp_nat_mul,div_eq_mul_inv]

theorem sample_step (u a h : ℝ) (n : ℕ) :
    decay u a (grid a h (n+1)) = decay u a (grid a h n)*exp (-h) := by
  rw [exact_samples,exact_samples,pow_succ,exp_neg]
  simp only [div_eq_mul_inv,mul_inv,mul_assoc]

theorem temporal_lag (a : ℝ) (hu : 0 < u) (hh : 0 < h) (hn : 0 < N) :
    decay u a (grid a h N) < be u h N := by
  have hlt : 1+h < exp h := by rw [add_comm]; exact add_one_lt_exp hh.ne'
  rw [exact_samples,be]
  exact div_lt_div_of_pos_left hu (by positivity) (pow_lt_pow_left₀ hlt (by positivity) hn.ne')

theorem consistency (hh : 0 < h) : 1 - (1+h)*exp (-h) ≤ h^2/2 := by
  let f := fun x : ℝ => x^2/2 + (1+x)*exp (-x)
  have df (x : ℝ) : HasDerivAt f (x*(1-exp (-x))) x := by
    have d := hasDerivAt_id' x
    convert ((d.pow 2).div_const 2).add ((d.const_add 1).mul d.neg.exp) using 1
    norm_num
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (df x).continuousAt.continuousWithinAt)
      (fun x _ => (df x).hasDerivWithinAt)
    intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    exact mul_nonneg hx' (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx')))
  have e := hm left_mem_Ici hh.le hh.le
  simp [f] at e
  linarith only [e]

theorem velocity_gap (a : ℝ) (hu : 0 < u) (hh : 0 < h) (n : ℕ) :
    be u h n - decay u a (grid a h n) ≤ u*h/2 := by
  induction n with
  | zero =>
    rw [initial_be,start_grid,initial_decay,sub_self]
    positivity
  | succ i ih =>
    let z := decay u a (grid a h i)
    have hz : 0 < z := decay_pos hu _ _
    have hz' : z ≤ u := (le_abs_self _).trans (decay_bound hu (grid_order a hh i))
    have hc := (mul_le_mul_of_nonneg_left (consistency hh) hz.le).trans
      (mul_le_mul_of_nonneg_right hz' (by positivity))
    rw [be_update,sample_step,sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < 1+h)]
    unfold z at hc
    linarith only [ih,hc]

theorem time_bound (a : ℝ) (hu : 0 < u) (hh : 0 < h) (n : ℕ) :
    0 ≤ (be u h n)^2 - (decay u a (grid a h n))^2 ∧
    (be u h n)^2 - (decay u a (grid a h n))^2 ≤ u^2*h := by
  have hd := decay_pos hu a (grid a h n)
  have hl : decay u a (grid a h n) ≤ be u h n := by
    rcases Nat.eq_zero_or_pos n with h0|hp
    · rw [h0,start_grid,initial_decay,initial_be]
    exact (temporal_lag a hu hh hp).le
  have hb : be u h n ≤ u := (le_abs_self _).trans ((admissible_be hu hh n).2 n le_rfl)
  have hs : be u h n + decay u a (grid a h n) ≤ 2*u := by linarith only [hl,hb]
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ hd.le hl _),?_⟩
  rw [sq_sub_sq]
  exact (mul_le_mul hs (velocity_gap a hu hh n) (sub_nonneg.mpr hl) (by positivity)).trans_eq
    (by ring)

theorem strict_time (a : ℝ) (hu : 0 < u) (hh : 0 < h) (hn : 0 < N) :
    (decay u a (grid a h N))^2 - (be u h N)^2 < 0 :=
  sub_neg.mpr (pow_lt_pow_left₀ (temporal_lag a hu hh hn) (decay_pos hu _ _).le (by decide))

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.exact_samples
#print axioms Kasumi.Impact.Relax.sample_step
#print axioms Kasumi.Impact.Relax.temporal_lag
#print axioms Kasumi.Impact.Relax.consistency
#print axioms Kasumi.Impact.Relax.velocity_gap
#print axioms Kasumi.Impact.Relax.time_bound
#print axioms Kasumi.Impact.Relax.strict_time
