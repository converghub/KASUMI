import selection_weak_entropy

/-! Local characterization of the distributional entropy sign.
An open cell can be probed away from the sheet. Nonnegative action
on every forward test requires a nonnegative interior density.
Strict positivity on every nonzero test additionally requires
density of the strictly positive set in each open forward cell. -/
noncomputable section
namespace Kasumi.Selection
open General Coupled General.Axial Onset Onset.Entropy MeasureTheory Set Filter
open scoped Topology

section Duality

/-- Nonnegative, compactly supported, continuously differentiable test
whose entire support is contained in forward time. -/
structure ForwardTest (φ : Scalar) : Prop where
  test : Test univ φ
  future : ∀ x ∈ tsupport φ, 0 ≤ x 0
  nonneg : ∀ x, 0 ≤ φ x

theorem forward_nonzero {φ : Scalar} (h : ForwardTest φ) {x : X} (hx : φ x ≠ 0) :
    0 < x 0 := by
  by_contra! he
  have hc : Continuous (fun t => φ (Ignition.line 0 0 x t)) :=
    h.test.smooth.continuous.comp (continuous_const.add
      ((continuous_id.sub continuous_const).smul continuous_const))
  have hv : φ (Ignition.line 0 0 x (x 0)) ≠ 0 := by rwa [Ignition.here]
  have e : ∀ᶠ t in 𝓝[<] (x 0), φ (Ignition.line 0 0 x t) ≠ 0 :=
    (hc.continuousWithinAt (x := x 0)).eventually (eventually_ne_nhds hv)
  obtain ⟨t,ht',h'⟩ := (e.and self_mem_nhdsWithin).exists
  have hu := h.future _ (subset_tsupport φ ht')
  rw [Ignition.clock] at hu
  exact not_lt_of_ge hu (lt_of_lt_of_le h' he)

theorem forward_plateau {U : Set X} (u : IsOpen U) {x : X} (hx : x ∈ U)
    (hp : ∀ y ∈ U, 0 < y 0) :
    ∃ φ, ForwardTest φ ∧ tsupport φ ⊆ U ∧ φ x = 1 := by
  obtain ⟨ψ,hψ,hs,hx'⟩ := Impact.Atlas.local_plateau u isCompact_singleton
    (singleton_subset_iff.mpr hx)
  have hj : tsupport (ψ * ψ) ⊆ U := tsupport_mul_subset_left.trans hs
  refine ⟨ψ * ψ,⟨⟨hψ.smooth.mul hψ.smooth,hψ.cpt.mul_right,subset_univ _⟩,
    fun y hy => (hp y (hj hy)).le,fun _ => mul_self_nonneg _⟩,hj,?_⟩
  rw [Pi.mul_apply,hx' x (mem_singleton _),one_mul]

variable {C E : Type*} [MeasurableSpace E] [Fintype C] {g : Geometry C E}
  {P : C → Current} {f : C → Scalar} {φ : Scalar} {c : C} {x : X}

def activeCell (g : Geometry C E) (c : C) := g.cell c ∩ {x : X | 0 < x 0}

def NonnegativeAction (g : Geometry C E) (P : C → Current) :=
  ∀ φ, ForwardTest φ → 0 ≤ g.action φ P

def PositiveAction (g : Geometry C E) (P : C → Current) :=
  ∀ φ, ForwardTest φ → φ ≠ 0 → 0 < g.action φ P

/-- An interior density can be detected by a test away from every
sheet. The surface sign is part of the assumptions. -/
structure SignData (g : Geometry C E) (P : C → Current) (f : C → Scalar) : Prop where
  cells : ∀ c, IsOpen (g.cell c)
  cover : ∀ᵐ x ∂volume, ∃! c, x ∈ g.cell c
  off : ∀ c y, g.point y ∉ g.cell c
  continuous : ∀ c x, x ∈ activeCell g c → ContinuousAt (f c) x
  balance : ∀ φ, ForwardTest φ → TestedIdentity g φ P f
  jump : ∀ y, 0 ≤ g.point y 0 → 0 ≤ g.jump P y

theorem active_open (d : SignData g P f) (c : C) : IsOpen (activeCell g c) :=
  (d.cells c).inter (isOpen_lt continuous_const (continuous_apply 0))

theorem dedicated_test (d : SignData g P f) (hx : x ∈ activeCell g c)
    {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ φ, ForwardTest φ ∧ tsupport φ ⊆ activeCell g c ∩ U ∧ φ x = 1 := by
  obtain ⟨V,hv,ho,he⟩ := mem_nhds_iff.mp (inter_mem ((active_open d c).mem_nhds hx) hu)
  obtain ⟨φ,t,hs,hp⟩ := forward_plateau ho he (fun _ hy => (hv hy).1.2)
  exact ⟨φ,t,hs.trans hv,hp⟩

theorem isolate_action (d : SignData g P f) (t : ForwardTest φ)
    (u : tsupport φ ⊆ g.cell c) :
    g.action φ P = ∫ x in g.cell c, f c x * φ x := by
  classical
  have h : g.sheet φ (g.jump P) = 0 := by
    have z (y : E) : φ (g.point y) = 0 := by
      by_contra hz
      exact d.off c y (u (subset_tsupport φ hz))
    simp only [Geometry.sheet,z,mul_zero,integral_zero]
  rw [(d.balance φ t).identity,h,add_zero,Geometry.body,Finset.sum_eq_single c]
  · intro j _ hne
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (d.cells j).measurableSet,ae_restrict_of_ae d.cover] with y hy hv
    by_cases hz : φ y = 0
    · exact mul_eq_zero_of_right _ hz
    exact (hne (hv.unique hy (u (subset_tsupport φ hz)))).elim
  exact fun h => (h (Finset.mem_univ _)).elim

theorem local_negative (d : SignData g P f) (hx : x ∈ activeCell g c) (hn : f c x < 0) :
    ∃ φ, ForwardTest φ ∧ tsupport φ ⊆ activeCell g c ∧ φ x = 1 ∧ g.action φ P < 0 := by
  have v : {y | f c y < 0} ∈ 𝓝 x := (d.continuous c x hx).eventually (gt_mem_nhds hn)
  obtain ⟨φ,t,u,h⟩ := dedicated_test d hx v
  refine ⟨φ,t,fun _ hy => (u hy).1,h,?_⟩
  rw [isolate_action d t (fun _ hy => (u hy).1.1),← neg_pos,← integral_neg]
  have hp : 0 ≤ᵐ[volume.restrict (g.cell c)] fun y => -(f c y * φ y) := by
    filter_upwards with y
    change 0 ≤ -(f c y * φ y)
    by_cases hz : φ y = 0
    · rw [hz,mul_zero,neg_zero]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt
      ((u (subset_tsupport φ hz)).2 : f c y < 0)) (t.nonneg y))
  apply (setIntegral_pos_iff_support_of_nonneg_ae hp ((d.balance φ t).bulk c).neg).mpr
  apply Measure.measure_pos_of_mem_nhds volume (x := x)
  have j := ((d.continuous c x hx).mul t.test.smooth.continuous.continuousAt).neg
  have hs : -(f c x * φ x) ≠ 0 := by rw [h,mul_one]; exact neg_ne_zero.mpr hn.ne
  exact inter_mem (j.eventually (eventually_ne_nhds hs)) ((d.cells c).mem_nhds hx.1)

theorem local_nonpositive (d : SignData g P f) (hx : x ∈ activeCell g c)
    (h : x ∉ closure {y | y ∈ activeCell g c ∧ 0 < f c y}) :
    ∃ φ, ForwardTest φ ∧ tsupport φ ⊆ activeCell g c ∧ φ x = 1 ∧ g.action φ P ≤ 0 := by
  obtain ⟨φ,t,u,hp⟩ := dedicated_test d hx (isClosed_closure.isOpen_compl.mem_nhds h)
  refine ⟨φ,t,fun _ hy => (u hy).1,hp,?_⟩
  rw [isolate_action d t (fun _ hy => (u hy).1.1)]
  apply integral_nonpos
  intro y
  change f c y * φ y ≤ 0
  by_cases hy : φ y = 0
  · rw [hy,mul_zero]
  have hy' := u (subset_tsupport φ hy)
  exact mul_nonpos_of_nonpos_of_nonneg
    (le_of_not_gt fun j => hy'.2 (subset_closure ⟨hy'.1,j⟩)) (t.nonneg y)

theorem sheet_nonnegative (d : SignData g P f) (t : ForwardTest φ) :
    0 ≤ g.sheet φ (g.jump P) := by
  apply integral_nonneg
  intro y
  change 0 ≤ g.jump P y * φ (g.point y)
  by_cases h : φ (g.point y) = 0
  · rw [h,mul_zero]
  exact mul_nonneg (d.jump y (t.future _ (subset_tsupport φ h))) (t.nonneg _)

theorem interior_pairing (d : SignData g P f) (t : ForwardTest φ)
    (h : ∀ c, ∀ x ∈ activeCell g c, 0 ≤ f c x) (c : C) :
    0 ≤ᵐ[volume.restrict (g.cell c)] (fun x => f c x * φ x) := by
  filter_upwards [ae_restrict_mem (d.cells c).measurableSet] with x hx
  change 0 ≤ f c x * φ x
  by_cases e : φ x = 0
  · rw [e,mul_zero]
  exact mul_nonneg (h c x ⟨hx,forward_nonzero t e⟩) (t.nonneg _)

theorem nonnegative_action_iff (d : SignData g P f) :
    NonnegativeAction g P ↔ ∀ c, ∀ x ∈ activeCell g c, 0 ≤ f c x := by
  constructor
  · intro h c x hx
    by_contra! hn
    obtain ⟨φ,t,_,_,hi⟩ := local_negative d hx hn
    exact (not_lt_of_ge (h φ t)) hi
  intro h φ t
  rw [(d.balance φ t).identity]
  exact add_nonneg (Finset.sum_nonneg fun c _ =>
    integral_nonneg_of_ae (interior_pairing d t h c)) (sheet_nonnegative d t)

theorem positive_region (d : SignData g P f) (t : ForwardTest φ) (hne : φ ≠ 0) :
    ∃ c, ∃ x ∈ activeCell g c, 0 < φ x := by
  obtain ⟨y,hy⟩ : ∃ y, φ y ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have h : {z | 0 < φ z} ∈ 𝓝 y :=
    t.test.smooth.continuous.continuousAt.eventually (lt_mem_nhds (lt_of_le_of_ne (t.nonneg y) hy.symm))
  obtain ⟨x,hx,hc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Measure.measure_pos_of_mem_nhds volume h).ne' (ae_restrict_of_ae d.cover)
  obtain ⟨c,ht⟩ := hc.exists
  exact ⟨c,x,⟨ht,forward_nonzero t (ne_of_gt hx)⟩,hx⟩

theorem positive_cell (d : SignData g P f) (t : ForwardTest φ)
    (h : ∀ c, ∀ x ∈ activeCell g c, 0 ≤ f c x) (hx : x ∈ activeCell g c)
    (hp : 0 < f c x) (ht : 0 < φ x) :
    0 < ∫ x in g.cell c, f c x * φ x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (interior_pairing d t h c)
    ((d.balance φ t).bulk c)).mpr
  apply Measure.measure_pos_of_mem_nhds volume (x := x)
  have j := (d.continuous c x hx).mul t.test.smooth.continuous.continuousAt
  exact inter_mem (j.eventually (eventually_ne_nhds (mul_pos hp ht).ne'))
    ((d.cells c).mem_nhds hx.1)

theorem positive_action_iff (d : SignData g P f) :
    PositiveAction g P ↔
      (∀ c, ∀ x ∈ activeCell g c, 0 ≤ f c x) ∧
      ∀ c, ∀ x ∈ activeCell g c, x ∈ closure {y | y ∈ activeCell g c ∧ 0 < f c y} := by
  constructor
  · intro h
    constructor
    · apply (nonnegative_action_iff d).mp
      intro φ t
      by_cases hz : φ = 0
      · rw [hz]
        simp [Geometry.action,dx,Pi.zero_def]
      exact (h φ t hz).le
    intro c x hx
    by_contra hn
    obtain ⟨φ,t,_,hp,he⟩ := local_nonpositive d hx hn
    exact not_lt_of_ge he (h φ t (fun j => by rw [j,Pi.zero_apply] at hp; exact zero_ne_one hp))
  rintro ⟨h,k⟩ φ t hn
  obtain ⟨c,x,hx,hp⟩ := positive_region d t hn
  have ht : {z | 0 < φ z} ∈ 𝓝 x :=
    t.test.smooth.continuous.continuousAt.eventually (lt_mem_nhds hp)
  obtain ⟨y,hy,hr,hf⟩ := mem_closure_iff_nhds.mp (k c x hx) _ ht
  rw [(d.balance φ t).identity]
  exact add_pos_of_pos_of_nonneg ((positive_cell d t h hr hf hy).trans_le
    (Finset.single_le_sum (fun j _ => integral_nonneg_of_ae (interior_pairing d t h j))
      (Finset.mem_univ c))) (sheet_nonnegative d t)

end Duality

variable {q : Shock.Strength} {M Y Z b a : ℝ} {w J φ : Scalar} {x : X}

def weakProduction (q : Shock.Strength) (M Y Z b a : ℝ) (w J : Scalar)
    (c : Bool) (x : X) :=
  mechanical q M Y Z b a w c x + J x * (1-2*w x)/thermalProduct b w x

theorem sum_at {ι : Type*} [Fintype ι] (F : ι → Scalar)
    (h : ∀ i, ContinuousAt (F i) x) : ContinuousAt (fun z => ∑ i, F i z) x :=
  tendsto_finset_sum (f := F) (a := fun i => F i x) _ (fun i _ => h i)

theorem divergence_at {B : Current} (h : ∀ k, ContDiffAt ℝ 1 (B k) x) :
    ContinuousAt (divergence B) x := by
  apply sum_at (fun k => dx k (B k))
  intro k
  have hv := ((h k).fderiv_right (m := 0) (by norm_num)).continuousAt
  exact (Continuous.continuousAt (f := fun L : X →L[ℝ] ℝ => L (basis k))
    (continuous_id.clm_apply continuous_const)).comp hv

theorem weak_production_cont (q : Shock.Strength) (Y Z : ℝ)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : Continuous w) (hJ : Continuous J)
    (hr : WeakTransport b M w J) (ht : 0 ≤ x 0) (h : WarmPair b w x) (c : Bool) :
    ContinuousAt (weakProduction q M Y Z b a w J c) x := by
  have s : ContinuousAt (Onset.Entropy.shear b a w) x := by
    apply sum_at (fun i y => (Hidden.slope b a i)^2 / mixedTemp b a w i y)
    intro i
    exact continuousAt_const.div₀ (weak_temperature a i hw hJ hr).1.continuousAt
      (warm_component a i ht h).ne'
  have m : ContinuousAt (mechanical q M Y Z b a w c) x :=
    (sum_at (fun i => divergence (component (flow q M Y Z b a 0 w) (slider i) c))
      (fun i => divergence_at (fun k => slide_regular q M Y Z 0 w hb ha c i k ht))).add s
  have e : Continuous (Ignition.base b) :=
    continuous_const.add (continuous_const.mul (continuous_apply 0))
  have b₁ : Continuous (thermalProduct b w) :=
    (e.add hw).mul (e.add (continuous_const.sub hw))
  exact m.add ((hJ.continuousAt.mul (continuousAt_const.sub
    (continuousAt_const.mul hw.continuousAt))).div₀ b₁.continuousAt (product_pos h).ne')

theorem entropy_sign_data (q : Shock.Strength) (Y Z : ℝ)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : Continuous w) (hJ : Continuous J)
    (hr : WeakTransport b M w J) (warm : ∀ x : X, 0 ≤ x 0 → WarmPair b w x) :
    let p := shifted q M Y Z b a w J
    SignData p.geo (total p) (weakProduction q M Y Z b a w J) := by
  have cover := (Onset.solution q M Y Z hb ha).cover
  rw [zones,Measure.restrict_univ] at cover
  refine ⟨MovingGraph.cells_open (Shock.plane (M-q.Q)),cover,?_,?_,?_,?_⟩
  · intro c y
    change Impact.Atlas.face (Shock.plane (M-q.Q)) y ∉
      Impact.Atlas.side (Shock.plane (M-q.Q)) (MovingGraph.sideSign c)
    simp [Impact.Atlas.side,Impact.Atlas.level_face]
  · intro c x hx
    have ht : 0 < x 0 := hx.2
    exact weak_production_cont q Y Z hb ha hw hJ hr ht.le (warm x ht.le) c
  · intro φ t
    exact weak_entropy_balance (q := q) Y Z hb ha hw hJ hr t.test t.future
      (fun x hx => warm x (t.future x hx))
  intro y hy
  exact (surface q M Y Z 0 w hb ha y hy).2.le

def entropyMargin (q : Shock.Strength) (M Y Z b a : ℝ) (w J : Scalar)
    (c : Bool) (x : X) :=
  mechanical q M Y Z b a w c x * thermalProduct b w x + J x * (1-2*w x)

theorem margin_factor (q : Shock.Strength) (M Y Z a : ℝ) (J : Scalar)
    (h : WarmPair b w x) (c : Bool) :
    entropyMargin q M Y Z b a w J c x =
      weakProduction q M Y Z b a w J c x * thermalProduct b w x := by
  rw [entropyMargin,weakProduction,add_mul,div_mul_cancel₀ _ (product_pos h).ne']

theorem sign_factor (q : Shock.Strength) (M Y Z a : ℝ) (J : Scalar)
    (h : WarmPair b w x) (c : Bool) :
    (0 ≤ weakProduction q M Y Z b a w J c x ↔ 0 ≤ entropyMargin q M Y Z b a w J c x) ∧
    (0 < weakProduction q M Y Z b a w J c x ↔ 0 < entropyMargin q M Y Z b a w J c x) := by
  rw [margin_factor q M Y Z a J h c]
  exact ⟨(mul_nonneg_iff_of_pos_right (product_pos h)).symm,
    (mul_pos_iff_of_pos_right (product_pos h)).symm⟩

/-- For a single continuous solution, a negative bulk margin anywhere
in an open future cell can be isolated from the positive shock sheet. -/
theorem entropy_nonnegative_iff (q : Shock.Strength) (Y Z : ℝ)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : Continuous w) (hJ : Continuous J)
    (hr : WeakTransport b M w J) (warm : ∀ x : X, 0 ≤ x 0 → WarmPair b w x) :
    let p := shifted q M Y Z b a w J
    NonnegativeAction p.geo (total p) ↔
      ∀ c, ∀ x ∈ activeCell p.geo c, 0 ≤ entropyMargin q M Y Z b a w J c x := by
  dsimp only
  rw [nonnegative_action_iff (entropy_sign_data q Y Z hb ha hw hJ hr warm)]
  refine forall_congr' fun c => forall_congr' fun x => forall_congr' fun hx => ?_
  exact (sign_factor q M Y Z a J (warm x (le_of_lt hx.2)) c).1

/-- Strict action on every nonzero forward test allows the density to
vanish on a closed set without interior. Its positive set must meet
every open ball in each future cell. -/
theorem entropy_positive_iff (q : Shock.Strength) (Y Z : ℝ)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : Continuous w) (hJ : Continuous J)
    (hr : WeakTransport b M w J) (warm : ∀ x : X, 0 ≤ x 0 → WarmPair b w x) :
    let p := shifted q M Y Z b a w J
    PositiveAction p.geo (total p) ↔
      (∀ c, ∀ x ∈ activeCell p.geo c, 0 ≤ entropyMargin q M Y Z b a w J c x) ∧
      ∀ c, ∀ x ∈ activeCell p.geo c, x ∈ closure
        {y | y ∈ activeCell p.geo c ∧ 0 < entropyMargin q M Y Z b a w J c y} := by
  let p := shifted q M Y Z b a w J
  have d := entropy_sign_data q Y Z hb ha hw hJ hr warm
  have e (c : Bool) : {y | y ∈ activeCell p.geo c ∧ 0 < weakProduction q M Y Z b a w J c y} =
      {y | y ∈ activeCell p.geo c ∧ 0 < entropyMargin q M Y Z b a w J c y} := by
    ext y
    exact and_congr_right fun hy => (sign_factor q M Y Z a J (warm y (le_of_lt hy.2)) c).2
  have n := entropy_nonnegative_iff q Y Z hb ha hw hJ hr warm
  dsimp only at n ⊢
  unfold p at e
  rw [positive_action_iff d,← nonnegative_action_iff d,n]
  simp_rw [e]

end Kasumi.Selection
end

#print axioms Kasumi.Selection.forward_nonzero
#print axioms Kasumi.Selection.forward_plateau
#print axioms Kasumi.Selection.active_open
#print axioms Kasumi.Selection.dedicated_test
#print axioms Kasumi.Selection.isolate_action
#print axioms Kasumi.Selection.local_negative
#print axioms Kasumi.Selection.local_nonpositive
#print axioms Kasumi.Selection.sheet_nonnegative
#print axioms Kasumi.Selection.interior_pairing
#print axioms Kasumi.Selection.nonnegative_action_iff
#print axioms Kasumi.Selection.positive_region
#print axioms Kasumi.Selection.positive_cell
#print axioms Kasumi.Selection.positive_action_iff
#print axioms Kasumi.Selection.sum_at
#print axioms Kasumi.Selection.divergence_at
#print axioms Kasumi.Selection.weak_production_cont
#print axioms Kasumi.Selection.entropy_sign_data
#print axioms Kasumi.Selection.margin_factor
#print axioms Kasumi.Selection.sign_factor
#print axioms Kasumi.Selection.entropy_nonnegative_iff
#print axioms Kasumi.Selection.entropy_positive_iff
