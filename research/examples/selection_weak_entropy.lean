import selection_entropy
import selection_weak

/-! Entropy balance for continuous weak transport on the moving shock.
The gas and the two sliders carry the jump. Eight common shear
currents contribute through an ambient distributional identity.
The logarithm only needs positive temperatures on the test support.
No transverse derivative of the exchanged energy is required. -/
noncomputable section
namespace Kasumi.Selection
open General Coupled General.Axial Onset Onset.Entropy MeasureTheory Set Filter
open scoped Topology

variable {q : Shock.Strength} {M Y Z b a : ℝ} {w J φ : Scalar} {x : X}

/-- A positive extension, equal to the identity above a chosen support floor. -/
def floorTemp (d z : ℝ) := z + Evolve.start (d-z) / d

theorem floorTemp_pos {d : ℝ} (h : 0 < d) (z : ℝ) : 0 < floorTemp d z := by
  rw [floorTemp,Evolve.start]
  rcases le_or_gt d z with u|u
  · exact add_pos_of_pos_of_nonneg (h.trans_le u) (by positivity)
  rw [max_eq_left (sub_nonneg.mpr u.le)]
  rw [add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ h]
  nlinarith only [sq_nonneg (d-2*z),sq_pos_of_pos h]

theorem floorTemp_rate (d z : ℝ) :
    HasDerivAt (floorTemp d) (1-(2*max (d-z) 0)/d) z := by
  have i := hasDerivAt_id' z
  have g := (Evolve.start_rate _).comp z (i.const_sub d)
  exact (i.add (g.div_const d)).congr_deriv (by ring)

theorem floorTemp_eq {d z : ℝ} (h : d ≤ z) : floorTemp d z = z := by
  simp [floorTemp,Evolve.start,max_eq_right (sub_nonpos.mpr h)]

def logFactor (d z : ℝ) := (1-(2*max (d-z) 0)/d) / floorTemp d z

theorem logFactor_cont {d : ℝ} (h : 0 < d) : Continuous (logFactor d) := by
  have c : Continuous (floorTemp d) :=
    continuous_iff_continuousAt.mpr fun z => (floorTemp_rate d z).continuousAt
  exact (continuous_const.sub ((continuous_const.mul
    ((continuous_const.sub continuous_id').max continuous_const)).div_const _)).div c
      (fun z => (floorTemp_pos h z).ne')

theorem logFactor_eq {d z : ℝ} (h : d ≤ z) : logFactor d z = 1/z := by
  simp [logFactor,floorTemp_eq h,max_eq_right (sub_nonpos.mpr h)]

theorem renorm_log {d : ℝ} (hd : 0 < d) (hw : Continuous w) (hj : Continuous J)
    (hr : WeakTransport b M w J) :
    Continuous (fun x => Real.log (floorTemp d (w x))) ∧
    Continuous (fun x => logFactor d (w x)*J x) ∧
    WeakTransport b M (fun x => Real.log (floorTemp d (w x)))
      (fun x => logFactor d (w x)*J x) := by
  have c : Continuous (floorTemp d) :=
    continuous_iff_continuousAt.mpr fun z => (floorTemp_rate d z).continuousAt
  have hf := (c.comp hw).log (fun x => (floorTemp_pos hd (w x)).ne')
  have hp := ((logFactor_cont hd).comp hw).mul hj
  refine ⟨hf,hp,(transport_iff _ _ hf hp).mpr ?_⟩
  intro x r
  have e := (transport_iff b M hw hj).mp hr x r
  exact ((floorTemp_rate d _).log (floorTemp_pos hd _).ne').comp r e

theorem support_floor (t : Test univ φ) (hw : Continuous w) (h : ∀ x ∈ tsupport φ, 0 < w x) :
    ∃ d > 0, ∀ x ∈ tsupport φ, d ≤ w x := by
  by_cases j : (tsupport φ).Nonempty
  · obtain ⟨x,hx,m⟩ := IsCompact.exists_isMinOn t.compact j hw.continuousOn
    exact ⟨w x,h x hx,fun _ hy => m hy⟩
  exact ⟨1,one_pos,fun x hx => (j ⟨x,hx⟩).elim⟩

/-- A single whole-space test of one current, with all pairings summable. -/
structure AmbientBalance (φ : Scalar) (B : Current) (g : Scalar) : Prop where
  flux : ∀ k, Integrable (fun x => B k x * dx k φ x) volume
  production : Integrable (fun x => g x * φ x) volume
  identity : -(∑ k, ∫ x, B k x * dx k φ x) = ∫ x, g x * φ x

theorem ambient_transport (t : Test univ φ) (hw : Continuous w) (hj : Continuous J)
    (hr : WeakTransport b M w J) :
    AmbientBalance φ (fun k x => Carrier.stream b M k x * w x) J := by
  have i (k : Slot) : Integrable (fun x => Carrier.stream b M k x * w x * dx k φ x) volume :=
    pairing_integrable ((Carrier.stream_regular b M k).continuous.mul hw)
      (dx_cont t.smooth k) (t.compact.fderiv_apply ℝ _)
  have j : Integrable (fun x => J x * φ x) volume :=
    pairing_integrable hj t.smooth.continuous t.compact
  have e : (fun x => ∑ k, Carrier.stream b M k x * w x * dx k φ x) =
      fun x => w x * Carrier.rate b M φ x := by
    funext x
    rw [← Carrier.stream_product,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have u : Integrable (fun x => w x * Carrier.rate b M φ x) volume := by
    rw [← e]
    exact integrable_finset_sum _ fun k _ => i k
  refine ⟨i,j,?_⟩
  rw [← integral_finset_sum _ (fun k _ => i k),e]
  have p := hr φ t
  rw [integral_add u j] at p
  exact neg_eq_of_add_eq_zero_right p

theorem ambient_restrict {A B : Current} {f g : Scalar}
    (ha : AmbientBalance φ A f)
    (e : ∀ x ∈ tsupport φ, ∀ k, A k x = B k x)
    (d : ∀ x ∈ tsupport φ, f x = g x) : AmbientBalance φ B g := by
  have eh (k : Slot) : (fun x => A k x * dx k φ x) = fun x => B k x * dx k φ x := by
    funext x
    by_cases h : x ∈ tsupport φ
    · rw [e x h k]
    have hx : fderiv ℝ φ x = 0 := by
      by_contra h₀
      exact h (tsupport_fderiv_subset ℝ (subset_tsupport _ h₀))
    simp [dx,hx]
  have dh : (fun x => f x * φ x) = fun x => g x * φ x := by
    funext x
    by_cases h : φ x = 0
    · rw [h,mul_zero,mul_zero]
    rw [d x (subset_tsupport φ h)]
  refine ⟨fun k => ?_,?_,?_⟩
  · rw [← eh k]
    exact ha.flux k
  · rw [← dh]
    exact ha.production
  simp_rw [← eh,← dh]
  exact ha.identity

theorem ambient_log (t : Test univ φ) (hw : Continuous w) (hj : Continuous J)
    (hr : WeakTransport b M w J) (hp : ∀ x ∈ tsupport φ, 0 < w x) :
    AmbientBalance φ (fun k x => Carrier.stream b M k x * Real.log (w x)) (fun x => J x / w x) := by
  obtain ⟨d,hd,he⟩ := support_floor t hw hp
  obtain ⟨c,r,v⟩ := renorm_log hd hw hj hr
  refine ambient_restrict (ambient_transport t c r v) ?_ ?_
  · intro x hx k
    rw [floorTemp_eq (he x hx)]
  intro x hx
  rw [logFactor_eq (he x hx),one_div,div_eq_mul_inv,mul_comm]

section Superposition

variable {ι C E : Type*} [Fintype ι] [Fintype C] [MeasurableSpace E]
variable {φ : Scalar} {g : Geometry C E}

theorem ambient_sum {B : ι → Current} {s : ι → Scalar}
    (hb : ∀ i, AmbientBalance φ (B i) (s i)) :
    AmbientBalance φ (fun k x => ∑ i, B i k x) (fun x => ∑ i, s i x) := by
  have h₁ (k : Slot) : (∫ x, (∑ i, B i k x) * dx k φ x) = ∑ i, ∫ x, B i k x * dx k φ x := by
    simp only [Finset.sum_mul]
    exact integral_finset_sum _ fun i _ => (hb i).flux k
  have h₂ : (∫ x, (∑ i, s i x) * φ x) = ∑ i, ∫ x, s i x * φ x := by
    simp only [Finset.sum_mul]
    exact integral_finset_sum _ fun i _ => (hb i).production
  constructor
  · intro k
    simp only [Finset.sum_mul]
    exact integrable_finset_sum _ fun i _ => (hb i).flux k
  · simp only [Finset.sum_mul]
    exact integrable_finset_sum _ fun i _ => (hb i).production
  simp only [h₁,h₂]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hb i).identity

theorem integral_over_cells (cover : ∀ᵐ x ∂volume, ∃! c, x ∈ g.cell c)
    (cells : ∀ c, MeasurableSet (g.cell c)) {f : Scalar} (h : Integrable f volume) :
    (∑ c, ∫ x in g.cell c, f x) = ∫ x, f x := by
  classical
  simp_rw [← integral_indicator (cells _)]
  rw [← integral_finset_sum _ (fun c _ => h.indicator (cells c))]
  apply integral_congr_ae
  filter_upwards [cover] with x hx
  obtain ⟨c,hc,unique⟩ := hx
  rw [Finset.sum_eq_single c,Set.indicator_of_mem hc]
  · intro d _ hne
    exact Set.indicator_of_not_mem (fun h => hne (unique d h)) _
  exact fun h => (h (Finset.mem_univ _)).elim

theorem ambient_cells (cover : ∀ᵐ x ∂volume, ∃! c, x ∈ g.cell c)
    (cells : ∀ c, MeasurableSet (g.cell c)) {B : Current} {s : Scalar}
    (h : AmbientBalance φ B s) :
    g.action φ (fun _ => B) = g.body φ (fun _ => s) := by
  rw [Geometry.action,Geometry.body,Finset.sum_comm,
    integral_over_cells cover cells h.production]
  simp_rw [integral_over_cells cover cells (h.flux _)]
  exact h.identity

end Superposition

section Overlay

variable {C E : Type*} [Fintype C] [MeasurableSpace E]
variable {φ : Scalar} {g : Geometry C E} {A P : C → Current} {B : Current}
  {f : C → Scalar} {s : Scalar}

/-- Full distributional identity for one test, including finite bulk,
surface and first-derivative pairings. -/
structure TestedIdentity (g : Geometry C E) (φ : Scalar) (P : C → Current) (f : C → Scalar) :
    Prop where
  identity : g.action φ P = g.body φ f + g.sheet φ (g.jump P)
  bulk : g.bulkOK φ f
  area : g.areaOK φ (g.jump P)
  flux : ∀ c k, Integrable (fun x => P c k x * dx k φ x) (volume.restrict (g.cell c))

omit [Fintype C] in
theorem ambient_jump (g : Geometry C E)
    (e : ∀ c k x, P c k x = A c k x + B k x) :
    g.jump P = g.jump A := by
  have n (c : C) (x : X) (ν : Vec) (v : ℝ) :
      normalFlux (P c) x ν v = normalFlux (A c) x ν v + normalFlux B x ν v := by
    simp only [normalFlux,e,mul_add,Finset.sum_add_distrib]
  funext y
  rw [Geometry.jump,n,n,add_sub_add_right_eq_sub]
  rfl

/-- Superposition with a current common to all cells. Its balance is only
assumed distributionally on the entire ambient space. -/
theorem ambient_overlay (cover : ∀ᵐ x ∂volume, ∃! c, x ∈ g.cell c)
    (cells : ∀ c, MeasurableSet (g.cell c))
    (ha : TestedIdentity g φ A f) (hb : AmbientBalance φ B s)
    (e : ∀ c k x, P c k x = A c k x + B k x) :
    TestedIdentity g φ P (fun c x => f c x + s x) := by
  have z (c : C) (k : Slot) :
      (∫ x in g.cell c, P c k x * dx k φ x) =
      (∫ x in g.cell c, A c k x * dx k φ x) + ∫ x in g.cell c, B k x * dx k φ x := by
    simp only [e,add_mul]
    exact integral_add (ha.flux c k) (hb.flux k).restrict
  have u : g.action φ P = g.action φ A + g.action φ (fun _ => B) := by
    simp only [Geometry.action,z,Finset.sum_add_distrib,neg_add]
  have h (c : C) : (∫ x in g.cell c, (f c x+s x)*φ x) =
      (∫ x in g.cell c, f c x * φ x) + ∫ x in g.cell c, s x * φ x := by
    simp only [add_mul]
    exact integral_add (ha.bulk c) hb.production.restrict
  have k : g.body φ (fun c x => f c x + s x) =
      g.body φ f + g.body φ (fun _ => s) := by
    simp only [Geometry.body,h,Finset.sum_add_distrib]
  constructor
  · rw [u,k,ha.identity,ambient_cells cover cells hb,ambient_jump g e,add_right_comm]
  · intro c
    simp only [add_mul]
    exact (ha.bulk c).add hb.production.restrict
  · rw [ambient_jump g e]
    exact ha.area
  intro c k
  simp only [e,add_mul]
  exact (ha.flux c k).add (hb.flux k).restrict

end Overlay

def temperatureRate (b a : ℝ) (J : Scalar) (i : Hidden.I) (x : X) :=
  (Hidden.slope b a i)^2 + Carrier.supply liquid solid J (.inr i) x

def entropyRate (b a : ℝ) (w J : Scalar) (i : Hidden.I) (x : X) :=
  temperatureRate b a J i x / mixedTemp b a w i x

def hiddenCurrent (M b a : ℝ) (w : Scalar) (i : Hidden.I) : Current :=
  fun k x => Carrier.stream (Hidden.slope b a i) M k x * Real.log (mixedTemp b a w i x)

theorem weak_temperature (a : ℝ) (i : Hidden.I) (hw : Continuous w) (hJ : Continuous J)
    (hr : WeakTransport b M w J) :
    Continuous (mixedTemp b a w i) ∧ Continuous (temperatureRate b a J i) ∧
    WeakTransport (Hidden.slope b a i) M (mixedTemp b a w i) (temperatureRate b a J i) := by
  have h : Continuous (mixedTemp b a w i) := by
    refine (continuous_const.add (continuous_const.mul (continuous_apply 0))).add ?_
    unfold Carrier.increment
    split_ifs <;> apply Continuous.add <;> first | exact hw | exact continuous_const.sub hw | exact continuous_const
  have j : Continuous (temperatureRate b a J i) := by
    refine continuous_const.add ?_
    unfold Carrier.supply
    split_ifs <;> apply Continuous.sub <;> first | exact hJ | exact continuous_const
  refine ⟨h,j,(transport_iff _ _ h j).mpr ?_⟩
  intro x t
  have base : HasDerivAt (fun s =>
      1+(Hidden.slope b a i)^2 * Ignition.line (Hidden.slope b a i) M x s 0)
      ((Hidden.slope b a i)^2) t := by
    simp only [Ignition.clock]
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul ((Hidden.slope b a i)^2)).const_add 1)
  refine base.add ?_
  have v := (transport_iff _ _ hw hJ).mp hr x t
  by_cases hl : i = (0,true)
  · subst i
    simpa +decide [Carrier.increment,Carrier.supply,liquid,solid,Hidden.slope] using v
  by_cases hs : i = (3,true)
  · subst i
    simpa +decide [Carrier.increment,Carrier.supply,liquid,solid,Hidden.slope] using v.const_sub 1
  simp only [Carrier.increment,Carrier.supply,liquid,solid,Sum.inr.injEq,if_neg hl,if_neg hs,
    add_zero,sub_zero]
  exact hasDerivAt_const t 0

theorem weak_hidden (a : ℝ) (hw : Continuous w) (hJ : Continuous J) (hr : WeakTransport b M w J)
    (t : Test univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (warm : ∀ x ∈ tsupport φ, WarmPair b w x) :
    AmbientBalance φ (fun k x => ∑ i, hiddenCurrent M b a w i k x)
      (fun x => ∑ i, entropyRate b a w J i x) := by
  apply ambient_sum (B := hiddenCurrent M b a w) (s := entropyRate b a w J)
  intro i
  obtain ⟨h,j,v⟩ := weak_temperature a i hw hJ hr
  exact ambient_log t h j v (fun x hx => warm_component a i (ht x hx) (warm x hx))

theorem hidden_production (a : ℝ) (h : WarmPair b w x) (J : Scalar) :
    (∑ i, entropyRate b a w J i x) =
      Onset.Entropy.shear b a w x + J x * (1-2*w x) / thermalProduct b w x := by
  rw [← exchange_identity a h J]
  simp only [entropyRate,temperatureRate,add_div,Finset.sum_add_distrib,Onset.Entropy.shear]
  congr 1
  simp [Carrier.supply,liquid,solid,sub_div,Finset.sum_sub_distrib,ite_div]

/-- The gas and the two sliders may have a nonzero jump on the sheet. -/
def frontCurrent (p : Active.Mixed) (c : Bool) : Current :=
  fun k x => component p gas c k x +
    (component p (slider true) c k x + component p (slider false) c k x)

theorem split_current (q : Shock.Strength) (M Y Z b a : ℝ) (w J : Scalar)
    (c : Bool) (k : Slot) (x : X) :
    total (shifted q M Y Z b a w J) c k x = frontCurrent (flow q M Y Z b a 0 w) c k x +
      ∑ i, hiddenCurrent M b a w i k x := by
  rw [shifted_current,Entropy.total,group]
  simp only [frontCurrent,mixed_stream,hiddenCurrent]

theorem front_regular (q : Shock.Strength) (M Y Z : ℝ) (w : Scalar) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (ht : 0 ≤ x 0) (c : Bool) (k : Slot) :
    ContDiffAt ℝ 1 (frontCurrent (flow q M Y Z b a 0 w) c k) x := by
  refine ContDiffAt.add ?_ ((slide_regular q M Y Z 0 w hb ha c true k ht).add
    (slide_regular q M Y Z 0 w hb ha c false k ht))
  rw [gas_reduction]
  obtain ⟨r,t⟩ := gas_parameters q c
  exact (gas_smooth _ _ _ _ _ r t k).contDiffAt

theorem sum_divergence {A B : Current} (ha : ∀ k, ContDiffAt ℝ 1 (A k) x)
    (hb : ∀ k, ContDiffAt ℝ 1 (B k) x) :
    divergence (fun k y => A k y + B k y) x = divergence A x + divergence B x := by
  unfold divergence
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have u := (ha k).differentiableAt le_rfl
  have v := (hb k).differentiableAt le_rfl
  exact (along (u.add v) k).unique ((along u k).add (along v k))

theorem front_production (q : Shock.Strength) (M Y Z : ℝ) (w : Scalar)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ x 0) (c : Bool) :
    let p := flow q M Y Z b a 0 w
    divergence (frontCurrent p c) x = ∑ i, divergence (component p (slider i) c) x := by
  let p := flow q M Y Z b a 0 w
  have g (k : Slot) : ContDiffAt ℝ 1 (component p gas c k) x := by
    unfold p
    rw [gas_reduction]
    obtain ⟨r,t⟩ := gas_parameters q c
    exact (gas_smooth _ _ _ _ _ r t k).contDiffAt
  have h : divergence (component p gas c) x = 0 := by
    unfold p
    rw [gas_reduction]
    obtain ⟨r,t⟩ := gas_parameters q c
    exact gas_balance _ _ _ _ _ r t x
  have s (i : Bool) (k : Slot) : ContDiffAt ℝ 1 (component p (slider i) c k) x :=
    slide_regular q M Y Z 0 w hb ha c i k ht
  dsimp only
  unfold frontCurrent
  rw [sum_divergence g (fun k => (s true k).add (s false k)),h,zero_add,
    sum_divergence (s true) (s false),Fintype.sum_bool]

theorem tested_restrict {C E : Type*} [Fintype C] [MeasurableSpace E]
    {φ : Scalar} {g : Geometry C E} {P : C → Current} {f u : C → Scalar}
    (h : TestedIdentity g φ P f) (e : ∀ c x, x ∈ tsupport φ → f c x = u c x) :
    TestedIdentity g φ P u := by
  have j (c : C) : (fun x => f c x * φ x) = fun x => u c x * φ x := by
    funext x
    by_cases hx : φ x = 0
    · rw [hx,mul_zero,mul_zero]
    rw [e c x (subset_tsupport φ hx)]
  refine ⟨?_,fun c => ?_,h.area,h.flux⟩
  · rw [h.identity]
    simp only [Geometry.body,j]
  rw [← j]
  exact h.bulk c

/-- Exact weak production with no transverse derivatives of the
two-temperature field. The local assumptions apply only on the closed
support of the test. No sign of the exchange rate is required here. -/
theorem weak_entropy_balance {q : Shock.Strength} {M b a : ℝ} {w J φ : Scalar}
    (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : Continuous w) (hJ : Continuous J)
    (hr : WeakTransport b M w J)
    (t : Test univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (warm : ∀ x ∈ tsupport φ, WarmPair b w x) :
    let p := shifted q M Y Z b a w J
    TestedIdentity p.geo φ (total p) (fun c x =>
      mechanical q M Y Z b a w c x + J x * (1-2*w x) / thermalProduct b w x) := by
  let p := flow q M Y Z b a 0 w
  let g := (background q M Y Z b a).geo
  have hp := Onset.solution q M Y Z hb ha
  have cover := hp.cover
  rw [zones,Measure.restrict_univ] at cover
  have h : TestedIdentity g φ (frontCurrent p) (fun c => divergence (frontCurrent p c)) := by
    obtain ⟨e,h₁,h₂,h₃⟩ := local_form hp.geometry t (J := frontCurrent p)
      (fun c k x hx => front_regular q M Y Z w hb ha (ht x hx) c k)
    exact ⟨e,h₁,h₂,h₃⟩
  have e := ambient_overlay cover (Onset.measurable q M Y Z b a) h
    (weak_hidden a hw hJ hr t ht warm) (split_current q M Y Z b a w J)
  refine tested_restrict e ?_
  intro c x hx
  unfold p
  rw [front_production q M Y Z w hb ha (ht x hx) c,
    hidden_production a (warm x hx) J,mechanical,add_assoc]

theorem weak_entropy_margin {q : Shock.Strength} {M b a : ℝ} {w J φ : Scalar}
    (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : Continuous w) (hJ : Continuous J)
    (hr : WeakTransport b M w J)
    (t : Test univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (warm : ∀ x ∈ tsupport φ, WarmPair b w x)
    (good : ∀ c, ∀ x ∈ (background q M Y Z b a).geo.cell c, x ∈ tsupport φ →
      -(mechanical q M Y Z b a w c x * thermalProduct b w x) < J x * (1-2*w x))
    (hn : ∀ x, 0 ≤ φ x) (hne : φ ≠ 0) :
    0 < (shifted q M Y Z b a w J).geo.action φ (total (shifted q M Y Z b a w J)) := by
  let p := shifted q M Y Z b a w J
  have cover := (Onset.solution q M Y Z hb ha).cover
  rw [zones,Measure.restrict_univ] at cover
  have f := weak_entropy_balance (q := q) Y Z hb ha hw hJ hr t ht warm
  rw [f.identity]
  apply add_pos_of_pos_of_nonneg
  · refine strict_body t hn hne cover (Onset.measurable q M Y Z b a) f.bulk ?_
    intro c x hx hs
    rw [add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ (product_pos (warm x hs)),neg_mul]
    exact good c x hx hs
  apply integral_nonneg
  intro y
  change 0 ≤ p.geo.jump (total p) y * φ (p.geo.point y)
  by_cases hz : φ (p.geo.point y) = 0
  · rw [hz,mul_zero]
  exact mul_nonneg (surface q M Y Z 0 w hb ha y (ht _ (subset_tsupport φ hz))).2.le (hn _)

/-- The nominal source need not coincide with the actual continuous
distributional rate R. This bound certifies the sign of the entropy
action, without asserting energy balance for the nominal source. -/
theorem weak_entropy_checked {q : Shock.Strength} {M b a : ℝ} {w J R φ : Scalar}
    (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : Continuous w) (hR : Continuous R)
    (hr : WeakTransport b M w R)
    (t : Test univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (warm : ∀ x ∈ tsupport φ, WarmPair b w x)
    (r : Bool → Scalar)
    (audit : ∀ c, ∀ x ∈ (background q M Y Z b a).geo.cell c, x ∈ tsupport φ →
      |R x-J x| ≤ r c x ∧
      -(mechanical q M Y Z b a w c x * thermalProduct b w x) <
        J x*(1-2*w x) - r c x * |1-2*w x|)
    (hn : ∀ x, 0 ≤ φ x) (hne : φ ≠ 0) :
    0 < (shifted q M Y Z b a w J).geo.action φ (total (shifted q M Y Z b a w J)) := by
  refine weak_entropy_margin (q := q) (J := R) Y Z hb ha hw hR hr t ht warm ?_ hn hne
  intro c x hx hs
  obtain ⟨e,h⟩ := audit c x hx hs
  exact lt_of_lt_of_le h ((worst_rate ((abs_nonneg _).trans e) _ _).2 ⟨_,e,rfl⟩)

theorem weak_entropy_signed {q : Shock.Strength} {M b a : ℝ} {w J φ : Scalar}
    (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : Continuous w) (hJ : Continuous J)
    (hr : WeakTransport b M w J)
    (t : Test univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (warm : ∀ x ∈ tsupport φ, WarmPair b w x)
    (h : ∀ x ∈ tsupport φ, 0 ≤ J x * (1-2*w x))
    (hn : ∀ x, 0 ≤ φ x) (hne : φ ≠ 0) :
    0 < (shifted q M Y Z b a w J).geo.action φ (total (shifted q M Y Z b a w J)) := by
  refine weak_entropy_margin Y Z hb ha hw hJ hr t ht warm ?_ hn hne
  intro c x hx hs
  have p := mechanical_pos q M Y Z hb ha (ht x hs) (warm x hs) c hx
  exact lt_of_lt_of_le (neg_neg_of_pos (mul_pos p (product_pos (warm x hs)))) (h x hs)

theorem weak_entropy_test {q : Shock.Strength} {M b a : ℝ} {w J φ : Scalar}
    (Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : Continuous w) (hJ : Continuous J)
    (hr : WeakTransport b M w J)
    (h : ∀ x : X, 0 ≤ x 0 → w x ∈ Icc (0:ℝ) (1/2) ∧ 0 ≤ J x)
    (t : Test univ φ) (ht : ∀ x ∈ tsupport φ, 0 ≤ x 0)
    (hn : ∀ x, 0 ≤ φ x) (hne : φ ≠ 0) :
    0 < (shifted q M Y Z b a w J).geo.action φ (Onset.Entropy.total (shifted q M Y Z b a w J)) := by
  refine weak_entropy_signed Y Z hb ha hw hJ hr t ht
    (fun x hx => warm_half b (ht x hx) (h x (ht x hx)).1) ?_ hn hne
  intro x hx
  obtain ⟨k,g⟩ := h x (ht x hx)
  exact mul_nonneg g (by linarith only [k.2])

end Kasumi.Selection
end

#print axioms Kasumi.Selection.floorTemp_pos
#print axioms Kasumi.Selection.floorTemp_rate
#print axioms Kasumi.Selection.floorTemp_eq
#print axioms Kasumi.Selection.logFactor_cont
#print axioms Kasumi.Selection.logFactor_eq
#print axioms Kasumi.Selection.renorm_log
#print axioms Kasumi.Selection.support_floor
#print axioms Kasumi.Selection.ambient_transport
#print axioms Kasumi.Selection.ambient_restrict
#print axioms Kasumi.Selection.ambient_log
#print axioms Kasumi.Selection.ambient_sum
#print axioms Kasumi.Selection.integral_over_cells
#print axioms Kasumi.Selection.ambient_cells
#print axioms Kasumi.Selection.ambient_jump
#print axioms Kasumi.Selection.ambient_overlay
#print axioms Kasumi.Selection.weak_temperature
#print axioms Kasumi.Selection.weak_hidden
#print axioms Kasumi.Selection.hidden_production
#print axioms Kasumi.Selection.split_current
#print axioms Kasumi.Selection.front_regular
#print axioms Kasumi.Selection.sum_divergence
#print axioms Kasumi.Selection.front_production
#print axioms Kasumi.Selection.tested_restrict
#print axioms Kasumi.Selection.weak_entropy_balance
#print axioms Kasumi.Selection.weak_entropy_margin
#print axioms Kasumi.Selection.weak_entropy_checked
#print axioms Kasumi.Selection.weak_entropy_signed
#print axioms Kasumi.Selection.weak_entropy_test
