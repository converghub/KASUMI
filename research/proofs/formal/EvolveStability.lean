import EvolveFieldError

/-! A positive seed enforces uniqueness. There is still no uniform
modulus from the untransformed initial error and balance defects to
the field error over this data class. -/
noncomputable section
namespace Kasumi.Evolve
open Set Coupled General General.Thermal

theorem seed_constant {c : ℝ} (hc : 0 < c) : seedDense (fun _ => c) :=
  fun _ hx => subset_closure ⟨hx,.inr hc⟩

theorem positive_partition {u : Scalar} {p : State} (h : Schedule u)
    (small : ∀ x ∈ box, u x ≤ 1/2) (hc : seedDense u) (hp : Seeded u p)
    (i : Axis) {x : X} (hx : x ∈ box) : 0 < (p.field () i).e x := by
  have ha := add_nonneg hx.1 (h.nonneg x hx)
  have hu := pow_le_pow_left₀ ha (add_le_add hx.2.1 (small x hx)) 2
  have ht := mul_le_mul_of_nonneg_right (beta_bounds hx).2 (sq_nonneg (x 0 + u x))
  have hl := mul_nonneg (beta_bounds hx).1 (sq_nonneg (x 0 + u x))
  rw [seeded_form hp hx,determined_seed h hc hp hx,forecast]
  fin_cases i <;> norm_num [direction,base] <;> linarith

/-- Both fields satisfy the same equations everywhere in the model.
Their initial energy discrepancy can be arbitrarily small and their
lateral values agree. The target data have a unique solution. -/
theorem no_uniform_modulus {δ : ℝ} (hd : 0 < δ) :
    ∃ (u : Scalar) (p q : State), Schedule u ∧ seedDense u ∧ Seeded u p ∧ Problem q ∧
      (∀ r, Seeded u r → equalFields p r) ∧
      (∀ i x, x ∈ box → 0 < (p.field () i).e x ∧ 0 < (q.field () i).e x) ∧
      (∀ i x, x ∈ box → x 0 = 0 → |(p.field () i).e x - (q.field () i).e x| ≤ δ) ∧
      (∀ i x, x ∈ box → lateral x → values p x i = values q x i) ∧
      p.snapshot = q.snapshot ∧ (∀ φ d, p.eight φ d = q.eight φ d) ∧
      1 < gas p (center 1) - gas q (center 1) := by
  let c := min δ (1/2)
  have hc : 0 < c := lt_min hd (by norm_num)
  have h1 : c ≤ 1/2 := min_le_right _ _
  have hs := constant_schedule hc.le
  have hp := started hs
  have hq := problem false
  have hδ : c^2 ≤ δ := by
    have he := min_le_left δ (1/2 : ℝ)
    exact (by nlinarith : c^2 ≤ c).trans he
  refine ⟨_, _, _, hs, seed_constant hc, hp, hq, fun _ hr =>
    unique_seed hs (seed_constant hc) hp hr, ?_, ?_, ?_, lift_snapshot _ _, lift_eight _ _, ?_⟩
  · intro i x hx
    exact ⟨positive_partition hs (fun _ _ => h1) (seed_constant hc) hp i hx,
      positive false i hx⟩
  · intro i x hx ht
    rw [hp.data _ hx (.inl ht),hq.data _ hx (.inl ht),add_sub_cancel_left,abs_mul,
      abs_of_nonneg (mul_nonneg (beta_bounds hx).1 (sq_nonneg c))]
    exact (mul_le_of_le_one_left (mul_nonneg (beta_bounds hx).1 (sq_nonneg c))
      (direction_limit i)).trans ((mul_le_of_le_one_left (sq_nonneg c)
        (beta_bounds hx).2).trans hδ)
  · intro i x hx hl
    obtain ⟨pρ,pv,pp,pq,pF,pW,pτ⟩ := hp.mechanical i
    obtain ⟨qρ,qv,qp,qq,qF,qW,qτ⟩ := hq.mechanical i
    simp only [values,pρ,pv,pp,pq,pF,pW,pτ,qρ,qv,qp,qq,qF,qW,qτ,hp.phases,hq.phases,
      hp.transfer,hq.transfer,hp.entropy,hq.entropy,hp.closure x hx,hq.closure x hx,
      hp.data x hx (.inr hl),hq.data x hx (.inr hl),beta_lateral hl,zero_mul,mul_zero,add_zero]
  · simp [gas,firstBranch,lift,deposit,liftField,flow,shift,amplitude,base,direction,
      show Thermal.center 1 0 = 1 by simp [Thermal.center],beta_center,start,
      max_eq_left (by linarith : 0 ≤ 1 + c)]
    linarith [le_abs_self (1+c)]

end Kasumi.Evolve
#print axioms Kasumi.Evolve.seed_constant
#print axioms Kasumi.Evolve.positive_partition
#print axioms Kasumi.Evolve.no_uniform_modulus
