import onset_entropy

/-! An arbitrary signed liquid-solid transfer on the moving shock.
Bounds on individual temperatures and all conditions on production
are local to the test support. The gas and the two sliding constituents
keep their original entropy currents, including conduction. -/
noncomputable section
namespace Kasumi.Selection
open General Coupled General.Axial Onset Onset.Entropy MeasureTheory Set
open scoped Topology

def shifted (q : Shock.Strength) (M Y Z b a : ℝ) (w J : Scalar) :=
  Carrier.shift (background q M Y Z b a) liquid solid w J

variable {q : Shock.Strength} {M Y Z b a : ℝ} {w J φ : Scalar} {x : X}

/-- The two temperatures may reverse order. -/
def WarmPair (b : ℝ) (w : Scalar) (x : X) :=
  0 < 1+b^2*x 0+w x ∧ 0 < 1+b^2*x 0+(1-w x)

theorem warm_half (b : ℝ) (ht : 0 ≤ x 0) (h : w x ∈ Icc (0:ℝ) (1/2)) : WarmPair b w x :=
  ⟨add_pos_of_pos_of_nonneg (Ignition.base_pos ht) h.1,
    add_pos_of_pos_of_nonneg (Ignition.base_pos ht) (by linarith only [h.2])⟩

theorem warm_component (a : ℝ) (i : Hidden.I) (ht : 0 ≤ x 0) (hw : WarmPair b w x) :
    0 < mixedTemp b a w i x := by
  by_cases l : i = (0,true)
  · subst i
    simpa +decide [mixedTemp,Carrier.increment,liquid,solid,Hidden.slope] using hw.1
  by_cases s : i = (3,true)
  · subst i
    simpa +decide [mixedTemp,Carrier.increment,liquid,solid,Hidden.slope] using hw.2
  simp only [mixedTemp,Carrier.increment,liquid,solid,Sum.inr.injEq,if_neg l,if_neg s,add_zero]
  exact Ignition.base_pos ht

/-- The stored entropy current does not depend on the explicit
supply. Its derivative depends on the actual material energy rate. -/
theorem shifted_current (q : Shock.Strength) (M Y Z b a : ℝ) (w J : Scalar) :
    total (shifted q M Y Z b a w J) = total (flow q M Y Z b a 0 w) := rfl

theorem current_regular (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hw : ContDiff ℝ 1 w) (ht : 0 ≤ x 0) (h : WarmPair b w x)
    (i : Species) (c : Bool) (k : Slot) :
    ContDiffAt ℝ 1 (component (flow q M Y Z b a 0 w) i c k) x := by
  rcases i with (⟨⟩|i)|i
  · rw [show (Sum.inl (.inl ()) : Species) = gas from rfl,gas_reduction]
    obtain ⟨r,t⟩ := gas_parameters q c
    exact (gas_smooth _ _ _ _ _ r t k).contDiffAt
  · exact slide_regular q M Y Z 0 w hb ha c i k ht
  rw [mixed_stream]
  exact (Carrier.stream_regular _ _ k).contDiffAt.mul
    ((temperature_smooth b a i hw).contDiffAt.log (warm_component a i ht h).ne')

theorem component_rate (q : Shock.Strength) (Y Z a : ℝ) (c : Bool) (i : Hidden.I)
    (hw : ContDiff ℝ 1 w) (ht : 0 ≤ x 0) (h : WarmPair b w x)
    (hr : Carrier.rate b M w x = J x) :
    divergence (component (flow q M Y Z b a 0 w) (.inr i) c) x =
      ((Hidden.slope b a i)^2 + Carrier.supply liquid solid J (.inr i) x) /
        mixedTemp b a w i x := by
  have hp := warm_component a i ht h
  have t := (temperature_smooth b a i hw).differentiable le_rfl x
  rw [mixed_stream,stream_product _ _ _ (t.log hp.ne')]
  refine (Carrier.advect_log (Hidden.slope b a i) M
    (Carrier.increment_c1 liquid solid (.inr i) hw) hp).trans ?_
  have s := Carrier.carry_rate (Onset.pair q M Y Z b a) c (.inr i) hw x
  have r : ((background q M Y Z b a).field c (.inr i)).mass =
      Carrier.stream (Hidden.slope b a i) M := by
    funext k y
    rw [Bulk.Field.mass]
    change 1 * Carrier.stream (Hidden.slope b a i) M k y = _
    rw [one_mul]
  rw [r,Carrier.stream_product] at s
  rw [s,Carrier.supply,hr]
  rfl

/-- Product of the two moving thermal energies. -/
def thermalProduct (b : ℝ) (w : Scalar) (x : X) :=
  (1+b^2*x 0+w x)*(1+b^2*x 0+(1-w x))

theorem product_pos (h : WarmPair b w x) : 0 < thermalProduct b w x :=
  mul_pos h.1 h.2

theorem exchange_identity (a : ℝ) (h : WarmPair b w x) (J : Scalar) :
    J x / mixedTemp b a w (0,true) x - J x / mixedTemp b a w (3,true) x =
      J x * (1-2*w x) / thermalProduct b w x := by
  have l : mixedTemp b a w (0,true) x = 1+b^2*x 0+w x := by
    simp +decide [mixedTemp,Carrier.increment,liquid,solid,Hidden.slope]
  have s : mixedTemp b a w (3,true) x = 1+b^2*x 0+(1-w x) := by
    simp +decide [mixedTemp,Carrier.increment,liquid,solid,Hidden.slope]
  rw [l,s,div_sub_div _ _ h.1.ne' h.2.ne',thermalProduct]
  ring

theorem thermal_rate (q : Shock.Strength) (Y Z a : ℝ) (c : Bool)
    (hw : ContDiff ℝ 1 w) (ht : 0 ≤ x 0) (h : WarmPair b w x)
    (hr : Carrier.rate b M w x = J x) :
    (∑ i : Hidden.I, divergence (component (flow q M Y Z b a 0 w) (.inr i) c) x) =
      shear b a w x + J x * (1-2*w x) / thermalProduct b w x := by
  rw [← exchange_identity a h J]
  simp only [component_rate q Y Z a c _ hw ht h hr,add_div,Finset.sum_add_distrib,shear]
  congr 1
  simp [Carrier.supply,liquid,solid,sub_div,Finset.sum_sub_distrib,ite_div]

def mechanical (q : Shock.Strength) (M Y Z b a : ℝ) (w : Scalar) (c : Bool) (x : X) :=
  (∑ i, divergence (component (flow q M Y Z b a 0 w) (slider i) c) x) + shear b a w x

theorem mechanical_pos (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (ht : 0 ≤ x 0) (h : WarmPair b w x) (c : Bool)
    (hx : x ∈ (background q M Y Z b a).geo.cell c) :
    0 < mechanical q M Y Z b a w c x := by
  rw [mechanical,Fintype.sum_bool]
  exact add_pos_of_pos_of_nonneg (add_pos
    (slide_rate q M Y Z 0 w hb ha c true ht hx) (slide_rate q M Y Z 0 w hb ha c false ht hx))
    (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (warm_component a i ht h).le)

theorem entropy_density (q : Shock.Strength) (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hw : ContDiff ℝ 1 w) (ht : 0 ≤ x 0) (h : WarmPair b w x)
    (hr : Carrier.rate b M w x = J x) (c : Bool) :
    divergence (total (shifted q M Y Z b a w J) c) x =
      mechanical q M Y Z b a w c x + J x * (1-2*w x) / thermalProduct b w x := by
  let p := flow q M Y Z b a 0 w
  have d : divergence (total p c) x = ∑ i, divergence (component p i c) x := by
    unfold divergence
    rw [Finset.sum_comm (f := fun i k => dx k (component p i c k) x)]
    exact Finset.sum_congr rfl fun k _ => dx_sum (fun i => component p i c k)
      (fun i => (current_regular q M Y Z hb ha hw ht h i c k).differentiableAt le_rfl) k
  have g : divergence (component p gas c) x = 0 := by
    unfold p
    rw [gas_reduction]
    obtain ⟨r,t⟩ := gas_parameters q c
    exact gas_balance _ _ _ _ _ r t x
  rw [shifted_current,d,group,g,zero_add,thermal_rate q Y Z a c hw ht h hr,
    mechanical,Fintype.sum_bool,← add_assoc]

/-- An exact sign test on a bulk cell, including adverse exchange. -/
theorem density_iff (q : Shock.Strength) (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hw : ContDiff ℝ 1 w) (ht : 0 ≤ x 0) (h : WarmPair b w x)
    (hr : Carrier.rate b M w x = J x) (c : Bool) :
    0 < divergence (total (shifted q M Y Z b a w J) c) x ↔
      -(mechanical q M Y Z b a w c x * thermalProduct b w x) < J x * (1-2*w x) := by
  rw [entropy_density q Y Z hb ha hw ht h hr,add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ (product_pos h),neg_mul]

/-- The entropy law is local to the test support. This criterion can
use the two sliding contributions even when there is no shear. -/
theorem entropy_with_margin {q : Shock.Strength} {M b a : ℝ} {w J φ : Scalar}
    (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : ContDiff ℝ 1 w)
    (t : Test univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (warm : ∀ x ∈ tsupport φ, WarmPair b w x)
    (good : ∀ c, ∀ x ∈ (background q M Y Z b a).geo.cell c, x ∈ tsupport φ →
      -(mechanical q M Y Z b a w c x * thermalProduct b w x) < Carrier.rate b M w x * (1-2*w x))
    (hn : ∀ x, 0 ≤ φ x) (hne : φ ≠ 0) :
    0 < (shifted q M Y Z b a w J).geo.action φ (total (shifted q M Y Z b a w J)) := by
  let p := shifted q M Y Z b a w J
  have hp := Onset.solution q M Y Z hb ha
  have cover := hp.cover
  rw [zones,Measure.restrict_univ] at cover
  have z : ∀ c k x, x ∈ tsupport φ → ContDiffAt ℝ 1 (total p c k) x :=
    fun c k x hs => ContDiffAt.sum fun i _ =>
      current_regular q M Y Z hb ha hw (ht x hs) (warm x hs) i c k
  obtain ⟨e,ok,_⟩ := local_form hp.geometry t z
  change 0 < (background q M Y Z b a).geo.action φ (total p)
  rw [e]
  apply add_pos_of_pos_of_nonneg
  · refine strict_body t hn hne cover (Onset.measurable q M Y Z b a) ok ?_
    intro c x hx hs
    exact (density_iff (J:=Carrier.rate b M w) q Y Z hb ha hw
      (ht x hs) (warm x hs) rfl c).mpr (good c x hx hs)
  apply integral_nonneg
  intro y
  change 0 ≤ p.geo.jump (total p) y * φ (p.geo.point y)
  by_cases hn₀ : φ (p.geo.point y) = 0
  · rw [hn₀,mul_zero]
  exact mul_nonneg (surface q M Y Z 0 w hb ha y (ht _ (subset_tsupport φ hn₀))).2.le (hn _)

/-- The minimum entropy numerator contribution over an interval
of admissible material rates. Exact at one of the two endpoints. -/
theorem worst_rate {r : ℝ} (hr : 0 ≤ r) (j g : ℝ) :
    IsLeast {v : ℝ | ∃ u, |u-j| ≤ r ∧ v = u*g} (j*g-r*|g|) := by
  constructor
  · rcases le_total 0 g with h|h
    · exact ⟨j-r,by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hr],
        by rw [abs_of_nonneg h,sub_mul]⟩
    exact ⟨j+r,by rw [add_sub_cancel_left,abs_of_nonneg hr],
      by rw [abs_of_nonpos h,mul_neg,sub_neg_eq_add,add_mul]⟩
  rintro _ ⟨u,h,rfl⟩
  have e := mul_le_mul_of_nonneg_right h (abs_nonneg g)
  rw [← abs_mul] at e
  linarith only [(abs_le.mp e).1]

/-- The threshold is necessary and sufficient for a *pointwise*
strict sign for every rate in the stated uncertainty interval. -/
theorem worst_rate_iff {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (j g m : ℝ) :
    (∀ u, |u-j| ≤ r → 0 < m + u*g/d) ↔ -(m*d) < j*g-r*|g| := by
  have e (u : ℝ) : 0 < m + u*g/d ↔ -(m*d) < u*g := by
    rw [add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ hd,neg_mul]
  obtain ⟨⟨u,hu,eq⟩,bot⟩ := worst_rate hr j g
  constructor
  · intro ok
    rw [eq]
    exact (e u).mp (ok u hu)
  exact fun h v hv => (e v).mpr (lt_of_lt_of_le h (bot ⟨v,hv,rfl⟩))

/-- A two-sided residual can be compared with the exact sign margin
on each cell before testing the total entropy current. This does
not infer exact energy balance from a nonzero residual. -/
theorem entropy_checked {q : Shock.Strength} {M b a : ℝ} {w J φ : Scalar}
    (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : ContDiff ℝ 1 w)
    (t : Test univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (warm : ∀ x ∈ tsupport φ, WarmPair b w x)
    (r : Bool → Scalar)
    (audit : ∀ c, ∀ x ∈ (background q M Y Z b a).geo.cell c, x ∈ tsupport φ →
      |Carrier.rate b M w x-J x| ≤ r c x ∧
      -(mechanical q M Y Z b a w c x * thermalProduct b w x) <
        J x*(1-2*w x) - r c x * |1-2*w x|)
    (hn : ∀ x, 0 ≤ φ x) (hne : φ ≠ 0) :
    0 < (shifted q M Y Z b a w J).geo.action φ (total (shifted q M Y Z b a w J)) := by
  refine entropy_with_margin Y Z hb ha hw t ht warm ?_ hn hne
  intro c x hx hs
  obtain ⟨e,h⟩ := audit c x hx hs
  exact lt_of_lt_of_le h ((worst_rate ((abs_nonneg _).trans e) _ _).2 ⟨_,e,rfl⟩)

/-- Transfer may reverse with the temperature gradient. At equality
of the two temperatures no sign condition on the rate is required. -/
theorem entropy_signed {q : Shock.Strength} {M b a : ℝ} {w J φ : Scalar}
    (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : ContDiff ℝ 1 w)
    (t : Test univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (warm : ∀ x ∈ tsupport φ, WarmPair b w x)
    (hr : ∀ x ∈ tsupport φ, Carrier.rate b M w x = J x)
    (h : ∀ x ∈ tsupport φ, 0 ≤ J x * (1-2*w x))
    (hn : ∀ x, 0 ≤ φ x) (hne : φ ≠ 0) :
    0 < (shifted q M Y Z b a w J).geo.action φ (total (shifted q M Y Z b a w J)) := by
  refine entropy_with_margin Y Z hb ha hw t ht warm ?_ hn hne
  intro c x hx hs
  have p := mechanical_pos q M Y Z hb ha (ht x hs) (warm x hs) c hx
  rw [hr x hs]
  exact lt_of_lt_of_le (neg_neg_of_pos (mul_pos p (product_pos (warm x hs)))) (h x hs)

theorem entropy_test {q : Shock.Strength} {M b a : ℝ} {w J φ : Scalar}
    (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : ContDiff ℝ 1 w)
    (hr : ∀ x, Carrier.rate b M w x = J x)
    (h : ∀ x : X, 0 ≤ x 0 → w x ∈ Icc (0:ℝ) (1/2) ∧ 0 ≤ J x)
    (t : Test univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (hn : ∀ x, 0 ≤ φ x) (hne : φ ≠ 0) :
    0 < (shifted q M Y Z b a w J).geo.action φ (Onset.Entropy.total (shifted q M Y Z b a w J)) := by
  refine entropy_signed Y Z hb ha hw t ht
    (fun x hx => warm_half b (ht x hx) (h x (ht x hx)).1) (fun x _ => hr x) ?_ hn hne
  intro x hx
  obtain ⟨k,g⟩ := h x (ht x hx)
  exact mul_nonneg g (by linarith only [k.2])

end Kasumi.Selection
end

#print axioms Kasumi.Selection.warm_half
#print axioms Kasumi.Selection.warm_component
#print axioms Kasumi.Selection.shifted_current
#print axioms Kasumi.Selection.current_regular
#print axioms Kasumi.Selection.component_rate
#print axioms Kasumi.Selection.product_pos
#print axioms Kasumi.Selection.exchange_identity
#print axioms Kasumi.Selection.thermal_rate
#print axioms Kasumi.Selection.mechanical_pos
#print axioms Kasumi.Selection.entropy_density
#print axioms Kasumi.Selection.density_iff
#print axioms Kasumi.Selection.entropy_with_margin
#print axioms Kasumi.Selection.worst_rate
#print axioms Kasumi.Selection.worst_rate_iff
#print axioms Kasumi.Selection.entropy_checked
#print axioms Kasumi.Selection.entropy_signed
#print axioms Kasumi.Selection.entropy_test
