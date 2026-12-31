import wave_heat_closed

/-! WP53. Error propagation for all eight terms of the thermal balance.

The coefficients are independent of laboratory Mach number and shear
amplitudes for fixed transverse data and test. Readout variations remain
separate signed differences. The last statements combine thermal and
state estimates for the same observation interval. -/
noncomputable section
namespace Kasumi.Drive.Heating
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

section

/-- For fixed readouts, the gains follow the order of General.Flow.eight.
The two viscous and two readout-only channels have exactly zero gain. -/
def gain (W : Set X) (B D u A T : ℝ) : Fin 8 → ℝ :=
  ![shockRate W B D u A,dragRate W B u A,0,0,2*D*area W,growthRate W D u T,0,0]

def reading (d : Readouts) : Fin 8 → ℝ :=
  ![0,0,0,0,0,d.space,d.time-d.space,d.stopped-d.time]

theorem difference (p : Active.Mixed) (φ : Scalar) (d e : Readouts) (i : Fin 8) :
    p.eight φ d i - p.eight φ e i = reading d i - reading e i := by
  fin_cases i <;> simp [Flow.eight,reading]

variable (M Y Z : ℝ) {b a x y l u A T B D δ η : ℝ} {φ : Scalar}
  {p q : Active.Mixed}

theorem eight_rate (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : 1 < l) (hu : 1 ≤ u)
    (t : Envelope φ B D) (h : Support Y Z (tsupport φ) A T)
    (d : Readouts) (i : Fin 8) :
    Varies (Icc l u) (fun x => (field M Y Z b a x).eight φ d i)
      (gain (tsupport φ) B D u A T i) := by
  fin_cases i
  · exact shock_rate M Y Z hb ha hl hu t h
  · exact drag_rate M Y Z b a hl hu t h
  · exact visc M Y Z hb ha hl t.test false
  · exact visc M Y Z hb ha hl t.test true
  · exact slip_rate M Y Z hb ha hl t
  · have v := growth_rate M Y Z b a hl hu t h
    refine ⟨v.1,fun x hx y hy => ?_⟩
    change |d.space - (field M Y Z b a x).growth φ -
      (d.space - (field M Y Z b a y).growth φ)| ≤ _
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact v.2 x hx y hy
  · exact varies_constant _ (d.time-d.space)
  · exact varies_constant _ (d.stopped-d.time)

theorem eight_stable (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : 1 < l)
    (t : Test univ φ) (u : ℝ) :
    ∃ K : Fin 8 → ℝ, K 2 = 0 ∧ K 3 = 0 ∧ K 6 = 0 ∧ K 7 = 0 ∧
      ∀ d i, Varies (Icc l u) (fun x => (field M Y Z b a x).eight φ d i) (K i) := by
  obtain ⟨B,D,v⟩ := envelope t
  obtain ⟨A,T,h⟩ := support Y Z t.compact
  let U := max 1 u
  refine ⟨gain (tsupport φ) B D U A T,rfl,rfl,rfl,rfl,fun d i => ?_⟩
  have w := eight_rate M Y Z hb ha hl (le_max_left 1 u) v h d i
  exact ⟨w.1,fun x hx y hy =>
    w.2 x ⟨hx.1,hx.2.trans (le_max_right _ _)⟩ y ⟨hy.1,hy.2.trans (le_max_right _ _)⟩⟩

theorem balanced (h : Onset.Closed (wave x) M Y Z b a δ p) (t : Test univ φ)
    (d : Readouts) : ∑ i, p.eight φ d i = d.stopped + p.outflow φ - p.reversible φ := by
  have v := (h.tests φ t).1
  exact eight_balance v.localLaws v.test v.finite d

theorem ledger_change (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : 1 < l)
    (t : Envelope φ B D) (h : Support Y Z (tsupport φ) A T)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u)
    (hp : Onset.Closed (wave x) M Y Z b a δ p)
    (hq : Onset.Closed (wave y) M Y Z b a η q)
    (d e : Readouts) (i : Fin 8) :
    |p.eight φ d i - q.eight φ e i| ≤
      gain (tsupport φ) B D u A T i * |x-y| + |reading d i - reading e i| := by
  have v := eight_rate M Y Z hb ha hl ((hl.le.trans hx.1).trans hx.2) t h d i
  refine (abs_sub_le _ (q.eight φ d i) _).trans ?_
  rw [difference q,same_eight M Y Z hb ha hp,same_eight M Y Z hb ha hq]
  exact add_le_add (v.2 x hx y hy) le_rfl

def totalRate (W : Set X) (B D u A T : ℝ) := ∑ i, gain W B D u A T i

theorem total_change (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : 1 < l)
    (t : Envelope φ B D) (h : Support Y Z (tsupport φ) A T)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u)
    (hp : Onset.Closed (wave x) M Y Z b a δ p)
    (hq : Onset.Closed (wave y) M Y Z b a η q) :
    |(p.outflow φ - p.reversible φ) - (q.outflow φ - q.reversible φ)| ≤
      totalRate (tsupport φ) B D u A T * |x-y| := by
  let d : Readouts := ⟨0,0,0⟩
  have hp' := balanced M Y Z hp t.test d
  have hq' := balanced M Y Z hq t.test d
  simp only [d,zero_add] at hp' hq'
  rw [← hp',← hq',← Finset.sum_sub_distrib,totalRate,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  simpa only [sub_self,abs_zero,add_zero] using
    ledger_change M Y Z hb ha hl t h hx hy hp hq d d i

theorem outflow_change (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : 1 < l)
    (t : Envelope φ B D) (h : Support Y Z (tsupport φ) A T)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u)
    (hp : Onset.Closed (wave x) M Y Z b a δ p)
    (hq : Onset.Closed (wave y) M Y Z b a η q) :
    |p.outflow φ - q.outflow φ| ≤
      (totalRate (tsupport φ) B D u A T + workRate (tsupport φ) B D u A) * |x-y| := by
  have v := total_change M Y Z hb ha hl t h hx hy hp hq
  have w := (work_rate M Y Z hb ha hl ((hl.le.trans hx.1).trans hx.2) t h).2 x hx y hy
  dsimp only at w
  rw [← same_reversible M Y Z hp,← same_reversible M Y Z hq] at w
  rw [sub_sub_sub_comm] at v
  rw [add_mul]
  have z := abs_sub_le (p.outflow φ - q.outflow φ) (p.reversible φ - q.reversible φ) 0
  rw [sub_zero,sub_zero] at z
  exact z.trans (add_le_add v w)

end

section

/-- Separate parameter sensitivity, change of readout and the two exact
viscosity identities. The error bars compare actual integrals on the
two moving domains. They include no quadrature or roundoff allowance. -/
structure Report (φ : Scalar) (B D u A T r : ℝ) (p q : Active.Mixed) : Prop where
  equations : WeakSystem p φ ∧ WeakSystem q φ
  balance : ∀ d, ∑ i, p.eight φ d i = d.stopped + p.outflow φ - p.reversible φ
  trial : ∀ d, ∑ i, q.eight φ d i = d.stopped + q.outflow φ - q.reversible φ
  all_terms : ∀ d e i, |p.eight φ d i - q.eight φ e i| ≤
    gain (tsupport φ) B D u A T i * r + |reading d i - reading e i|
  viscosity : ∀ d e, p.eight φ d 2 = q.eight φ e 2 ∧ p.eight φ d 3 = q.eight φ e 3
  growth : |p.growth φ - q.growth φ| ≤ growthRate (tsupport φ) D u T * r
  reversible : |p.reversible φ - q.reversible φ| ≤ workRate (tsupport φ) B D u A * r
  outflow : |p.outflow φ - q.outflow φ| ≤
    (totalRate (tsupport φ) B D u A T + workRate (tsupport φ) B D u A) * r

variable (M Y Z : ℝ) {b a x y u A T B D δ η r : ℝ} {φ : Scalar}
  {p q : Active.Mixed}

theorem report (hb : 0 ≤ b) (ha : 0 ≤ a)
    (t : Envelope φ B D) (h : Support Y Z (tsupport φ) A T)
    (hx : 1 < x) (hy : 1 < y) (hu : x ≤ u) (hv : y ≤ u) (hr : |x-y| ≤ r)
    (hp : Onset.Closed (wave x) M Y Z b a δ p)
    (hq : Onset.Closed (wave y) M Y Z b a η q) :
    Report φ B D u A T r p q := by
  have hl := lt_min hx hy
  have ho := hx.le.trans hu
  have he : x ∈ Icc (min x y) u := ⟨min_le_left _ _,hu⟩
  have hf : y ∈ Icc (min x y) u := ⟨min_le_right _ _,hv⟩
  have h₁ := work_rate M Y Z hb ha hl ho t h
  have h₂ := growth_rate M Y Z b a hl ho t h
  have h₃ : 0 ≤ totalRate (tsupport φ) B D u A T :=
    Finset.sum_nonneg (fun i _ => (eight_rate M Y Z hb ha hl ho t h ⟨0,0,0⟩ i).1)
  refine ⟨⟨(hp.tests φ t.test).2,(hq.tests φ t.test).2⟩,
    balanced M Y Z hp t.test,balanced M Y Z hq t.test,?_,?_,?_,?_,?_⟩
  · intro d e i
    apply (ledger_change M Y Z hb ha hl t h he hf hp hq d e i).trans
    exact add_le_add (mul_le_mul_of_nonneg_left hr
      (eight_rate M Y Z hb ha hl ho t h d i).1) le_rfl
  · intro d e
    rw [same_eight M Y Z hb ha hp,same_eight M Y Z hb ha hq]
    constructor
    · exact (visc_eq M Y Z hb ha hx t.test false).trans (visc_eq M Y Z hb ha hy t.test false).symm
    · exact (visc_eq M Y Z hb ha hx t.test true).trans (visc_eq M Y Z hb ha hy t.test true).symm
  · rw [Flow.growth,Flow.growth,same_term M Y Z hb ha hp,same_term M Y Z hb ha hq]
    exact (h₂.2 x he y hf).trans (mul_le_mul_of_nonneg_left hr h₂.1)
  · rw [same_reversible M Y Z hp,same_reversible M Y Z hq]
    exact (h₁.2 x he y hf).trans (mul_le_mul_of_nonneg_left hr h₁.1)
  exact (outflow_change M Y Z hb ha hl t h he hf hp hq).trans
    (mul_le_mul_of_nonneg_left hr (add_nonneg h₃ h₁.1))

theorem closed_signal (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hx : 1 < x) (hp : Onset.Closed (wave x) M Y Z b a δ p) (k : ℝ) :
    signal k p = response k x := by
  have g := canonical M Y Z hb ha hx
  have hs := same_sheets M Y Z hp
  have hv := same_sheets M Y Z g.2
  have he : p.field true Axial.gas = (field M Y Z b a x).field true Axial.gas :=
    (hp.fixed true _ (by decide) (by decide)).1.trans
      (g.2.fixed true _ (by decide) (by decide)).1.symm
  rw [← measured M Y Z hb ha hM g k,signal,signal,he,hp.rows.geometry,g.2.rows.geometry,
    hs.2.1,hv.2.1]

theorem inverse_error {k : ℝ} (hk : 0 ≤ k) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |x-y| ≤ 3/4 * |response k x - response k y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm,abs_sub_comm (response k x)]
    exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr ((strict hk).monotoneOn hy hx h))]
  linarith only [(secant hk (le_refl 1) hy h (le_refl x)).1]

/-- No exact relative Mach number, exact state, or exact heat value is
used in the radius. The signal may be measured with finite error. -/
theorem residual_report {k d ε : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (t : Envelope φ B D) (h : Support Y Z (tsupport φ) A T)
    (hk : 0 ≤ k) (hx : 1 < x) (hy : 1 < y)
    (hp : Onset.Closed (wave x) M Y Z b a δ p) (hz : |signal k p-d| ≤ ε) :
    let R := 3/4 * (ε + |d-response k y|)
    |x-y| ≤ R ∧ Report φ B D (y+R) A T R p (field M Y Z b a y) := by
  intro R
  rw [closed_signal M Y Z hb ha hM hx hp] at hz
  have bound : |x-y| ≤ R :=
    (inverse_error hk hx.le hy.le).trans (mul_le_mul_of_nonneg_left
      ((abs_sub_le _ d _).trans (add_le_add hz le_rfl)) (by norm_num))
  have hxy := (abs_le.mp bound).2
  have hr := (abs_nonneg _).trans bound
  exact ⟨bound,report M Y Z hb ha t h hx hy (by linarith) (by linarith) bound hp
    (canonical M Y Z hb ha hy).2⟩

end

section

variable (M Y Z : ℝ) {b a c r s k d x A T B D : ℝ} {φ : Scalar}

/-- The same relative Mach interval controls WP49's state errors and all
heating channels. The state estimate uses the forward part of spacetime. -/
theorem readings (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (t : Envelope φ B D) (h : Support Y Z (tsupport φ) A T)
    (ht : ∀ y ∈ tsupport φ, 0 ≤ y 0) (w : Window k d c r s) :
    ∃ L J, Controls M Y Z b a c r (tsupport φ) L J ∧
      Observed M Y Z b a k d (recover k d) (field M Y Z b a (recover k d)) ∧
      ∀ z p, Observed M Y Z b a k d z p →
        z = recover k d ∧ |z-c| ≤ r ∧
        Onset.SameFuture (field M Y Z b a (recover k d)) p ∧
        FieldReport M c r L J (tsupport φ) p (field M Y Z b a c) ∧
        Report φ B D (c+r) A T r p (field M Y Z b a c) := by
  obtain ⟨L,J,g,v,spec⟩ := all_readings M Y Z hb ha hM t.test.compact ht w
  refine ⟨L,J,g,v,?_⟩
  intro z p hp
  obtain ⟨e,hz,u,f⟩ := spec z p hp
  have hc := w.openEnd.trans_le (sub_le_self _ (w.radius.trans w.nested))
  exact ⟨e,hz,u,f,report M Y Z hb ha t h hp.1.1 hc
    (by linarith [(abs_le.mp hz).2]) (le_add_of_nonneg_right w.radius)
    hz hp.1.2 (canonical M Y Z hb ha hc).2⟩

/-- Rational bisection produces the center and radius used in both
estimates. The derivative and test support envelopes exist for every
compact C¹ laboratory test. -/
theorem run (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (t : Test univ φ) (ht : ∀ y ∈ tsupport φ, 0 ≤ y 0)
    {k d ε : ℚ} (hk : 0 ≤ k) (hd : 1/2 < d) (he : 0 < ε) :
    let m : ℝ := runCenter k d ε
    let R : ℝ := runRadius k d ε
    1 < m - R ∧ 0 < R ∧ R ≤ ε ∧
    ∃ B D A T L J, Envelope φ B D ∧ Support Y Z (tsupport φ) A T ∧
      Controls M Y Z b a m R (tsupport φ) L J ∧
      Observed M Y Z b a k d (recover k d) (field M Y Z b a (recover k d)) ∧
      ∀ z p, Observed M Y Z b a k d z p →
        z = recover k d ∧ |z-m| ≤ R ∧
        Onset.SameFuture (field M Y Z b a (recover k d)) p ∧
        FieldReport M m R L J (tsupport φ) p (field M Y Z b a m) ∧
        Report φ B D (m+R) A T R p (field M Y Z b a m) := by
  intro m R
  obtain ⟨B,D,v⟩ := envelope t
  obtain ⟨A,T,h⟩ := support Y Z t.compact
  have w := run_spec hk hd he
  have a₀ := run_radius hk hd he
  obtain ⟨L,J,g,f,s⟩ := readings M Y Z hb ha hM v h ht w
  exact ⟨w.openEnd,Rat.cast_pos.mpr a₀.1,Rat.cast_le.mpr a₀.2.1,B,D,A,T,L,J,v,h,g,f,s⟩

end

end Kasumi.Drive.Heating
end

#print axioms Kasumi.Drive.Heating.difference
#print axioms Kasumi.Drive.Heating.eight_rate
#print axioms Kasumi.Drive.Heating.eight_stable
#print axioms Kasumi.Drive.Heating.balanced
#print axioms Kasumi.Drive.Heating.ledger_change
#print axioms Kasumi.Drive.Heating.total_change
#print axioms Kasumi.Drive.Heating.outflow_change
#print axioms Kasumi.Drive.Heating.report
#print axioms Kasumi.Drive.Heating.closed_signal
#print axioms Kasumi.Drive.Heating.inverse_error
#print axioms Kasumi.Drive.Heating.residual_report
#print axioms Kasumi.Drive.Heating.readings
#print axioms Kasumi.Drive.Heating.run
