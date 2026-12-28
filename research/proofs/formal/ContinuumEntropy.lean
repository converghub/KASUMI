import EulerRay

/-! Entropy transport on coordinate lines of the coupled Euler system.
The logarithm uses the positive effective pressure stored in the state.
Pressure work uses the physical pressure. -/
noncomputable section
namespace Kasumi.ContinuumEntropy
open Finset PhaseAffine PhaseDrag EulerRay
open FrontHeat (p U)
open NormalTrace (State u)
open StiffPhase (EOS)

variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

def entropy (g : EOS) (q : State A) := g.cv * (Real.log q.p - g.γ * Real.log q.ρ)
def current (g : EOS) (n : Axis A) (q : State A) := mass n q * entropy g q
def production (g : I → EOS) (q : I → State A) (k h : I → I → ℝ) (i : I) :=
  (heat (vel q) k i - lap h (temp g q) i) / temp g q i

theorem trace (g : EOS) (n : Axis A) (q : State A) :
    current g n q = FrontHeat.entropyFlux g n.ν n.D q := rfl

theorem temporal (g : EOS) (q : State A) :
    current g (time A) q = q.ρ * entropy g q := by
  simp [current,mass,NormalTrace.j,u,time]

omit [Fintype I] [Fintype A] in
theorem temperature_pos (g : I → EOS) (q : I → State A) (i : I) :
    0 < temp g q i :=
  div_pos (div_pos (q i).pressure (mul_pos (sub_pos.mpr (g i).exponent) (q i).density))
    (g i).capacity

omit [Fintype A] in
/-- Local Gibbs relation for the mass and internal energy fluxes.
The relative transport speed can vanish or have either sign. -/
theorem gibbs (g : EOS) (q : State A) (w dw dρ dP : ℝ) :
    q.ρ * w * (g.cv * (dP / q.p - g.γ * (dρ / q.ρ))) =
      (dw * U g q + w * (dP / (g.γ - 1) + dρ * g.q) + p g q * dw -
        (U g q + p g q) / q.ρ * (dρ * w + q.ρ * dw)) /
        (q.p / ((g.γ - 1) * q.ρ) / g.cv) := by
  have hg := sub_pos.mpr g.exponent
  have hr := q.density
  have hp := q.pressure
  have hc := g.capacity
  unfold U p
  field_simp
  ring

theorem current_deriv {g : EOS} {n : Axis A} {q : ℝ → State A} {t : ℝ} {r : Rates A}
    (d : Along g n q t r)
    (dρ : DifferentiableAt ℝ (fun s => (q s).ρ) t)
    (dP : DifferentiableAt ℝ (fun s => (q s).p) t) :
    HasDerivAt (fun s => current g n (q s))
      (entropy g (q t) * r.dm +
        (value g n (q t) r + p g (q t) * dot n.ν r.dv -
          (U g (q t) + p g (q t)) / (q t).ρ * r.dm) /
          ((q t).p / ((g.γ - 1) * (q t).ρ) / g.cv)) t := by
  have dw : HasDerivAt (fun s => u n.ν (q s) - n.D) (dot n.ν r.dv) t :=
    (HasDerivAt.sum (u := univ) fun a _ => (d.vel_eq a).const_mul (n.ν a)).sub_const _
  have dU := ((dP.hasDerivAt.div_const (g.γ - 1)).add_const g.pInf).add
    (dρ.hasDerivAt.mul_const g.q)
  have ds := ((dP.hasDerivAt.log (q t).pressure.ne').sub
    ((dρ.hasDerivAt.log (q t).density.ne').const_mul g.γ)).const_mul g.cv
  have em := d.mass_eq.unique (dρ.hasDerivAt.mul dw)
  have eu := (EulerRay.differentiate d).unique (dw.mul dU)
  convert d.mass_eq.mul ds using 1
  rw [em,eu]
  change entropy g (q t) * _ + _ = _ * entropy g (q t) + _
  rw [mul_comm (entropy g (q t))]
  exact congrArg (_ + ·) (gibbs g (q t) (u n.ν (q t) - n.D) (dot n.ν r.dv)
    (deriv (fun s => (q s).ρ) t) (deriv (fun s => (q s).p) t)).symm

variable {g : I → EOS} {n : B → Axis A} {q : I → State A}
  {k h : I → I → ℝ} {r : B → I → Rates A}

/-- The exchanged heat may cool an individual phase. In the sum the
exchange becomes a symmetric quadratic form in temperature differences. -/
theorem split (g : I → EOS) (q : I → State A) (k : I → I → ℝ) (hh : Symm h) :
    (∑ i, production g q k h i) =
      PhaseODE.friction (vel q) (temp g q) k + PhaseODE.conduction h (temp g q) := by
  rw [PhaseODE.conduction_eq (temperature_pos g q) hh, PhaseODE.friction,rate,dot,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold production
  ring

omit [Fintype A] in
theorem conduction_nonneg (g : I → EOS) (q : I → State A) (hh : Law h) :
    0 ≤ PhaseODE.conduction h (temp g q) :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (hh.2 i j) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (temperature_pos g q i).le)
        (temperature_pos g q j).le)

theorem nonneg (g : I → EOS) (q : I → State A) (hk : Law k) (hh : Law h) :
    0 ≤ ∑ i, production g q k h i := by
  rw [split g q k hh.1]
  exact add_nonneg (rate_nonneg _ _ (fun i =>
    div_nonneg zero_le_one (temperature_pos g q i).le) hk) (conduction_nonneg g q hh)

theorem strict (g : I → EOS) (hk : Law k) (hh : Law h) (hf : 0 < friction q k) :
    0 < ∑ i, production g q k h i := by
  rw [split g q k hh.1]
  refine add_pos_of_pos_of_nonneg ?_ (conduction_nonneg g q hh)
  obtain ⟨i,ht⟩ : ∃ i, 0 < heat (vel q) k i := by
    by_contra hn
    push_neg at hn
    exact (not_le_of_gt hf) (sum_nonpos fun j _ => hn j)
  exact sum_pos' (fun j _ => mul_nonneg (div_nonneg zero_le_one (temperature_pos g q j).le)
    (nonnegative _ hk j)) ⟨i,mem_univ i,mul_pos (div_pos zero_lt_one (temperature_pos g q i)) ht⟩

theorem weighted_zero (z d : I → I → ℝ) (hk : Law k)
    (hz : ∀ i j, 0 ≤ z i j) (hd : ∀ i j, 0 < d i j) :
    (∑ i, ∑ j, k i j * z i j / d i j) = 0 ↔ ∀ i j, 0 < k i j → z i j = 0 := by
  have hn (i j : I) := div_nonneg (mul_nonneg (hk.2 i j) (hz i j)) (hd i j).le
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => hn i j)]
  constructor
  · intro he i j hij
    have h := (sum_eq_zero_iff_of_nonneg (fun r _ => hn i r)).mp
      (he i (mem_univ i)) j (mem_univ j)
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (hd i j).ne')).resolve_left hij.ne'
  intro he i _
  refine sum_eq_zero fun j _ => ?_
  rcases (hk.2 i j).eq_or_lt with hij|hij
  · rw [← hij,zero_mul,zero_div]
  rw [he i j hij,mul_zero,zero_div]

/-- Equality requires velocity matching only on active drag edges,
and temperature matching only on active thermal edges. -/
theorem zero_iff (g : I → EOS) (q : I → State A) (hk : Law k) (hh : Law h) :
    (∑ i, production g q k h i) = 0 ↔
      (∀ i j, 0 < k i j → (q i).v = (q j).v) ∧
      (∀ i j, 0 < h i j → temp g q i = temp g q j) := by
  have ht := temperature_pos g q
  have hf : 0 ≤ PhaseODE.friction (vel q) (temp g q) k :=
    rate_nonneg _ _ (fun i => div_nonneg zero_le_one (ht i).le) hk
  have he : PhaseODE.friction (vel q) (temp g q) k =
      ∑ i, ∑ j, k i j * dist2 (vel q) i j / (2 * temp g q i) := by
    simp only [PhaseODE.friction,rate,dot,heat,div_eq_mul_inv,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [split g q k hh.1,add_eq_zero_iff_of_nonneg hf (conduction_nonneg g q hh),he,
    weighted_zero (dist2 (vel q)) (fun i _ => 2 * temp g q i) hk
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (fun i _ => mul_pos (by norm_num) (ht i)),
    PhaseODE.conduction,
    weighted_zero (fun i j => (temp g q i - temp g q j)^2)
      (fun i j => 2 * temp g q i * temp g q j) hh (fun _ _ => sq_nonneg _)
      (fun i j => mul_pos (mul_pos (by norm_num) (ht i)) (ht j))]
  have hv (i j : I) : dist2 (vel q) i j = 0 ↔ (q i).v = (q j).v := by
    rw [dist2,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [mem_univ,true_implies,sq_eq_zero_iff,sub_eq_zero,vel,funext_iff]
  simp only [hv,sq_eq_zero_iff,sub_eq_zero]

theorem balance {line : B → ℝ → I → State A} {x : B → ℝ}
    (a : At g n q k h r) (base : ∀ b, line b (x b) = q)
    (along : ∀ b i, Along (g i) (n b) (fun s => line b s i) (x b) (r b i))
    (reg : ∀ b i, DifferentiableAt ℝ (fun s => (line b s i).ρ) (x b) ∧
      DifferentiableAt ℝ (fun s => (line b s i).p) (x b)) :
    (∀ i, (∑ b, deriv (fun s => current (g i) (n b) (line b s i)) (x b)) =
      production g q k h i) ∧ 0 ≤ ∑ i, production g q k h i := by
  refine ⟨fun i => ?_,nonneg g q a.drag a.exchange⟩
  have he (b : B) : deriv (fun s => current (g i) (n b) (line b s i)) (x b) =
      entropy (g i) (q i) * (r b i).dm +
        (value (g i) (n b) (q i) (r b i) + p (g i) (q i) * dot (n b).ν (r b i).dv -
          (U (g i) (q i) + p (g i) (q i)) / (q i).ρ * (r b i).dm) / temp g q i := by
    simpa only [base,temp] using
      (current_deriv (along b i) (reg b i).1 (reg b i).2).deriv
  simp only [he,sum_add_distrib,div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum,
    a.mass_eq,local_balance a,mul_zero,sub_zero,zero_add,sub_add_cancel,production]

end Kasumi.ContinuumEntropy
#print axioms Kasumi.ContinuumEntropy.trace
#print axioms Kasumi.ContinuumEntropy.temporal
#print axioms Kasumi.ContinuumEntropy.temperature_pos
#print axioms Kasumi.ContinuumEntropy.gibbs
#print axioms Kasumi.ContinuumEntropy.current_deriv
#print axioms Kasumi.ContinuumEntropy.split
#print axioms Kasumi.ContinuumEntropy.conduction_nonneg
#print axioms Kasumi.ContinuumEntropy.nonneg
#print axioms Kasumi.ContinuumEntropy.strict
#print axioms Kasumi.ContinuumEntropy.weighted_zero
#print axioms Kasumi.ContinuumEntropy.zero_iff
#print axioms Kasumi.ContinuumEntropy.balance
