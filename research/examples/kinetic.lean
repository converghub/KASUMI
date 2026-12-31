import evolve_feedback
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! WP 44. The weak equation tests joint observations of position and velocity.
It assumes no material map and no time derivative of the region or velocity.
The support of volume is reconstructed on every slice. -/
noncomputable section
namespace Kasumi.Evolve.Feedback.Kinetic
open Coupled EvolveMotion TestBody Transport MeasureTheory Set
open scoped Topology NNReal BoundedContinuousFunction

/-- State space for simultaneous position and velocity observations. -/
abbrev Phase := Vec × Vec
abbrev Window := Icc (0:ℝ) 1

def loadAt (W : ℝ → Set Vec) (t : ℝ) : ℝ := Metric.infDist axis (frontier (W t))

def flow (a : ℝ → ℝ) (t : ℝ) := warpMap t (a t • axis)
def field (q : ℝ → ℝ) (t : ℝ) (x : Vec) := shearVec x + q t • axis

def flux (b : ℝ → ℝ) (v : ℝ → Vec → Vec) (φ : ℝ × Phase → ℝ) (t : ℝ) (x : Vec) :=
  fderiv ℝ φ (t,x,v t x) (1,v t x,b t • axis)

/-- The initial velocity is specified by the initial trace in phase space. -/
def TraceLaw (S : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec) (b : ℝ → ℝ) : Prop :=
  ∀ s ∈ Window, ∀ φ : ℝ × Phase → ℝ, ContDiff ℝ 1 φ →
    IntegrableOn (fun t => ∫ x in W t, flux b v φ t x) (Ioc 0 s) ∧
    (∫ t in Ioc 0 s, ∫ x in W t, flux b v φ t x) =
      (∫ x in W s, φ (s,x,v s x)) - ∫ p in S, φ (0,p,shearVec p)

structure Evolution (S : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec) (b : ℝ → ℝ) : Prop where
  compact : ∀ t ∈ Window, IsCompact (W t)
  velocity : ∀ t ∈ Window, ContinuousOn (v t) (W t)
  initial : W 0 = S
  force : ContinuousOn b Window
  law : TraceLaw S W v b

/-- The original rule uses the topological frontier of the reported region. -/
abbrev Weak (S : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec) :=
  Evolution S W v (loadAt W)

structure Primitive (b a q : ℝ → ℝ) : Prop where
  a0 : a 0 = 0
  q0 : q 0 = 0
  ca : ContDiff ℝ 1 a
  cq : ContDiff ℝ 1 q
  da : ∀ t ∈ Window, HasDerivAt a (q t) t
  dq : ∀ t ∈ Window, HasDerivAt q (b t) t

section Characteristics

variable {S : Set Vec} {b a q : ℝ → ℝ} {φ : ℝ × Phase → ℝ}

theorem along (q a : ℝ → ℝ) (t : ℝ) (p : Vec) :
    field q t (flow a t p) = shearVec p + q t • axis := by
  change shearVec (p + t • shearVec p + a t • axis) + q t • axis = _
  simp +decide [shearVec,transverse,axis,Pi.single_apply]

theorem flow_zero (hp : Primitive b a q) (p : Vec) : flow a 0 p = p := by
  change p + (0:ℝ) • shearVec p + a 0 • axis = _
  simp [hp.a0]

theorem field_zero (hp : Primitive b a q) : field q 0 = shearVec := by
  funext p
  simp [field,hp.q0]

theorem flow_rate (hp : Primitive b a q) {t : ℝ} (ht : t ∈ Window) (p : Vec) :
    HasDerivAt (fun s => flow a s p) (field q t (flow a t p)) t := by
  rw [along]
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (shearVec p)).const_add p).add
    ((hp.da t ht).smul_const axis)

def follow (b a q : ℝ → ℝ) (φ : ℝ × Phase → ℝ) (t : ℝ) (p : Vec) :=
  flux b (field q) φ t (flow a t p)

theorem follow_cont (hc : ContinuousOn b Window) (hp : Primitive b a q)
    (hφ : ContDiff ℝ 1 φ) :
    ContinuousOn (Function.uncurry (follow b a q φ)) (Window ×ˢ univ) := by
  have hf : Continuous (fun u : ℝ × Vec => flow a u.1 u.2) :=
    (continuous_snd.add (continuous_fst.smul (shear_lip.continuous.comp continuous_snd))).add
      ((hp.ca.continuous.comp continuous_fst).smul continuous_const)
  have hv : Continuous (fun u : ℝ × Vec => field q u.1 (flow a u.1 u.2)) :=
    (shear_lip.continuous.comp hf).add ((hp.cq.continuous.comp continuous_fst).smul continuous_const)
  have hb : ContinuousOn (fun u : ℝ × Vec => b u.1) (Window ×ˢ univ) :=
    hc.comp continuous_fst.continuousOn (fun _ hu => hu.1)
  exact (((hφ.continuous_fderiv le_rfl).comp
    (continuous_fst.prodMk (hf.prodMk hv))).continuousOn).clm_apply
      (continuousOn_const.prodMk (hv.continuousOn.prodMk (hb.smul continuousOn_const)))

theorem follow_change (hc : ContinuousOn b Window) (hp : Primitive b a q)
    (hφ : ContDiff ℝ 1 φ) {s : ℝ} (hs : s ∈ Window) (p : Vec) :
    (∫ t in Ioc (0:ℝ) s, follow b a q φ t p) =
      φ (s,flow a s p,field q s (flow a s p)) - φ (0,p,shearVec p) := by
  let f := fun t => φ (t,flow a t p,field q t (flow a t p))
  have hd (t : ℝ) (ht : t ∈ Window) : HasDerivAt f (follow b a q φ t p) t := by
    have hv : HasDerivAt (fun r => field q r (flow a r p)) (b t • axis) t := by
      simp only [along]
      exact ((hp.dq t ht).smul_const axis).const_add (shearVec p)
    exact (hφ.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk ((flow_rate hp ht p).prodMk hv))
  have ha : Icc (0:ℝ) s ⊆ Window := Icc_subset_Icc_right hs.2
  have hh : ContinuousOn (fun t => follow b a q φ t p) (Icc 0 s) :=
    (follow_cont hc hp hφ).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ha ht,trivial⟩)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (show ContinuousOn f (Icc 0 s) from fun t ht => (hd t (ha ht)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (ha (Ioo_subset_Icc_self ht))) (hh.intervalIntegrable_of_Icc hs.1)
  rw [intervalIntegral.integral_of_le hs.1] at e
  unfold f at e
  rwa [flow_zero hp,field_zero hp] at e

theorem forward (hk : IsCompact S) (hc : ContinuousOn b Window) (hp : Primitive b a q) :
    TraceLaw S (fun t => flow a t '' S) (field q) b := by
  intro s hs φ hφ
  have hi : Integrable (Function.uncurry (follow b a q φ))
      ((volume.restrict (Ioc 0 s)).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    have e : Icc (0:ℝ) s ×ˢ S ⊆ Window ×ˢ univ := Set.prod_mono
      (Icc_subset_Icc_right hs.2) (subset_univ _)
    exact (((follow_cont hc hp hφ).mono e).integrableOn_compact
      (isCompact_Icc.prod hk)).mono_set (Set.prod_mono Ioc_subset_Icc_self (Subset.refl S))
  have he : EqOn (fun t => ∫ x in flow a t '' S, flux b (field q) φ t x)
      (fun t => ∫ p in S, follow b a q φ t p) (Ioc 0 s) :=
    fun t _ => warp_integral hk.measurableSet t _ _
  have hj : IntegrableOn (fun t => ∫ p in S, follow b a q φ t p) (Ioc 0 s) := hi.integral_prod_left
  have hv : Continuous (field q s) := shear_lip.continuous.add continuous_const
  have hf : IntegrableOn (fun p => φ (s,flow a s p,field q s (flow a s p))) S :=
    (hφ.continuous.comp (continuous_const.prodMk
      ((flow a s).continuous.prodMk (hv.comp (flow a s).continuous)))).continuousOn.integrableOn_compact hk
  have hg : IntegrableOn (fun p => φ (0,p,shearVec p)) S :=
    (hφ.continuous.comp (continuous_const.prodMk
      (continuous_id.prodMk shear_lip.continuous))).continuousOn.integrableOn_compact hk
  refine ⟨hj.congr_fun he.symm measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he,integral_integral_swap hi]
  have hwap (f : Vec → ℝ) : (∫ x in flow a s '' S, f x) = ∫ p in S, f (flow a s p) :=
    warp_integral hk.measurableSet _ _ _
  rw [hwap,← integral_sub hf hg]
  exact setIntegral_congr_fun hk.measurableSet (fun p _ => follow_change hc hp hφ hs p)

end Characteristics

section Support

/-- Support of the restricted volume. No smoothness of the boundary is needed. -/
def carrier (U : Set Vec) : Set Vec :=
  {x | ∀ O : Set Vec, IsOpen O → x ∈ O → (volume.restrict U) O ≠ 0}

variable {U V : Set Vec}

theorem carrier_closed (U : Set Vec) : IsClosed (carrier U) := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro x hx
  change ¬ ∀ O : Set Vec, IsOpen O → x ∈ O → (volume.restrict U) O ≠ 0 at hx
  push_neg at hx
  obtain ⟨O,ho,hm,hz⟩ := hx
  exact ⟨O,fun _ hy h => h O ho hy hz,ho,hm⟩

theorem carrier_minimal (hv : IsClosed V) (h : ∀ᵐ x ∂volume.restrict U, x ∈ V) :
    carrier U ⊆ V :=
  fun _ hx => by_contra fun hn => hx Vᶜ hv.isOpen_compl hn (ae_iff.mp h)

theorem carrier_inside (h : IsClosed U) : carrier U ⊆ U :=
  carrier_minimal h (ae_restrict_mem h.measurableSet)

theorem carrier_compact (h : IsCompact U) : IsCompact (carrier U) :=
  h.of_isClosed_subset (carrier_closed U) (carrier_inside h.isClosed)

theorem carrier_ae (h : IsClosed U) : carrier U =ᵐ[volume] U := by
  let A := {O : Set Vec // IsOpen O ∧ (volume.restrict U) O = 0}
  obtain ⟨T,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i : A => i.val) (fun i => i.property.1)
  have hz : (volume.restrict U) (⋃ i : A, i.val) = 0 := by
    rw [← he]
    exact (measure_biUnion_null_iff ht).mpr (fun i _ => i.property.2)
  have ha : ∀ᵐ x ∂volume.restrict U, x ∈ carrier U := by
    refine ae_iff.mpr (measure_mono_null ?_ hz)
    intro x hx
    change ¬ ∀ O : Set Vec, IsOpen O → x ∈ O → (volume.restrict U) O ≠ 0 at hx
    push_neg at hx
    obtain ⟨O,ho,hm,hz'⟩ := hx
    exact mem_iUnion.mpr ⟨⟨O,ho,hz'⟩,hm⟩
  filter_upwards [(ae_restrict_iff' h.measurableSet).mp ha] with x hx
  exact propext ⟨fun h' => carrier_inside h h',hx⟩

theorem carrier_congr (h : U =ᵐ[volume] V) : carrier U = carrier V := by
  unfold carrier
  rw [Measure.restrict_congr_set h]

theorem carrier_id (h : IsClosed U) : carrier (carrier U) = carrier U :=
  carrier_congr (carrier_ae h)

theorem regular_carrier (h : IsClosed U) (d : U ⊆ closure (interior U)) : carrier U = U := by
  refine Subset.antisymm (carrier_inside h) (d.trans (closure_minimal ?_ (carrier_closed U)))
  intro x hx O ho ho'
  rw [Measure.restrict_apply ho.measurableSet]
  exact (((ho.inter isOpen_interior).measure_pos volume ⟨x,ho',hx⟩).trans_le
    (measure_mono (inter_subset_inter_right O interior_subset))).ne'

theorem observed_subset {f g : Vec → Phase}
    (hu : IsCompact U) (hv : IsCompact V)
    (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (h : ∀ ψ : Phase → ℝ, ContDiff ℝ 1 ψ → (∫ x in U, ψ (f x)) = ∫ x in V, ψ (g x)) :
    f '' carrier U ⊆ g '' carrier V := by
  have hk := (carrier_compact hv).image_of_continuousOn (hg.mono (carrier_inside hv.isClosed))
  obtain ⟨ψ,hs,hd,hr⟩ := hk.isClosed.isOpen_compl.exists_smooth_support_eq
  have test (y : Phase) : ψ y = 0 ↔ y ∈ g '' carrier V := by
    rw [← not_iff_not, ← mem_compl_iff, ← hs]
    rfl
  have hc : ContinuousOn (fun x => ψ (f x)) U := hd.continuous.comp_continuousOn hf
  have hn : 0 ≤ fun x => ψ (f x) := fun x => (hr (mem_range_self (f x))).1
  have hz : (∫ x in U, ψ (f x)) = 0 := by
    rw [h ψ (hd.of_le (by norm_num)),setIntegral_congr_set (carrier_ae hv.isClosed).symm]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => (test _).mpr ⟨x,hx,rfl⟩
  have ha := (integral_eq_zero_iff_of_nonneg hn (hc.integrableOn_compact hu)).mp hz
  have hclosed : IsClosed {x | x ∈ U ∧ ψ (f x) = 0} :=
    hu.isClosed.isClosed_eq hc continuousOn_const
  have hb := carrier_minimal hclosed ((ae_restrict_mem hu.measurableSet).and ha)
  rintro _ ⟨x,hx,rfl⟩
  exact (test _).mp (hb hx).2

theorem same_image {f g : Vec → Phase} (hu : IsCompact U) (hv : IsCompact V)
    (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (h : ∀ ψ : Phase → ℝ, ContDiff ℝ 1 ψ → (∫ x in U, ψ (f x)) = ∫ x in V, ψ (g x)) :
    f '' carrier U = g '' carrier V :=
  Subset.antisymm (observed_subset hu hv hf hg h)
    (observed_subset hv hu hg hf (fun ψ hψ => (h ψ hψ).symm))

end Support

section Duality

variable {S : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}
  {b a q : ℝ → ℝ} {s : ℝ} {ψ : Phase → ℝ}

/-- The inverse free-flight map is smooth, even at the corners of the initial shear. -/
def origin (a q : ℝ → ℝ) (u : ℝ × Phase) : Phase :=
  let w := u.2.2 - q u.1 • axis
  (u.2.1 - a u.1 • axis - u.1 • w, w)

def flight (a q : ℝ → ℝ) (p w : Vec) (t : ℝ) : ℝ × Phase :=
  (t,p + t • w + a t • axis,w + q t • axis)

theorem recover (a q : ℝ → ℝ) (p w : Vec) (t : ℝ) :
    origin a q (flight a q p w t) = (p,w) := by simp [origin,flight]

theorem launch (a q : ℝ → ℝ) (t : ℝ) (x u : Vec) :
    flight a q (origin a q (t,x,u)).1 (origin a q (t,x,u)).2 t = (t,x,u) := by
  simp [origin,flight]

theorem adjoint (hp : Primitive b a q) (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (ψ ∘ origin a q) := by
  apply hψ.comp
  have hw : ContDiff ℝ 1 (fun u : ℝ × Phase => u.2.2 - q u.1 • axis) :=
    (contDiff_snd.comp contDiff_snd).sub ((hp.cq.comp contDiff_fst).smul contDiff_const)
  exact (((contDiff_fst.comp contDiff_snd).sub
    ((hp.ca.comp contDiff_fst).smul contDiff_const)).sub (contDiff_fst.smul hw)).prodMk hw

theorem adjoint_flux (v : ℝ → Vec → Vec) (hp : Primitive b a q) (hψ : ContDiff ℝ 1 ψ)
    (hs : s ∈ Window) (x : Vec) : flux b v (ψ ∘ origin a q) s x = 0 := by
  have hf (p w : Vec) : HasDerivAt (flight a q p w)
      (1,w + q s • axis,b s • axis) s := by
    have hx := (((hasDerivAt_id' s).smul_const w).const_add p).add ((hp.da s hs).smul_const axis)
    rw [one_smul] at hx
    exact (hasDerivAt_id' s).prodMk (hx.prodMk (((hp.dq s hs).smul_const axis).const_add w))
  let i := origin a q (s,x,v s x)
  have hv : i.2 + q s • axis = v s x := sub_add_cancel _ _
  have h := ((adjoint hp hψ).differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s (hf i.1 i.2)
  have hi : flight a q i.1 i.2 s = (s,x,v s x) := launch _ _ _ _ _
  rw [hi,hv] at h
  have hh : (ψ ∘ origin a q) ∘ flight a q i.1 i.2 = fun _ => ψ (i.1,i.2) := by
    funext t
    simp only [Function.comp_apply,recover]
  rw [hh] at h
  exact h.unique (hasDerivAt_const _ _)

def readout (v : ℝ → Vec → Vec) (a q : ℝ → ℝ) (t : ℝ) (x : Vec) :=
  origin a q (t,x,v t x)

theorem invariant (hw : TraceLaw S W v b) (hp : Primitive b a q)
    (hs : s ∈ Window) (hψ : ContDiff ℝ 1 ψ) :
    (∫ x in W s, ψ (readout v a q s x)) = ∫ p in S, ψ (p,shearVec p) := by
  have hi := (hw s hs _ (adjoint hp hψ)).2
  have hz : (∫ t in Ioc 0 s, ∫ x in W t, flux b v (ψ ∘ origin a q) t x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ ht =>
      setIntegral_eq_zero_of_forall_eq_zero fun x _ => adjoint_flux v hp hψ
        ⟨ht.1.le,ht.2.trans hs.2⟩ x
  rw [hz] at hi
  have h0 (p : Vec) : (ψ ∘ origin a q) (0,p,shearVec p) = ψ (p,shearVec p) := by
    simp [origin,hp.a0,hp.q0]
  simp only [h0] at hi
  exact sub_eq_zero.mp hi.symm

theorem measured_graph (hw : Evolution S W v b) (hp : Primitive b a q)
    (hs : s ∈ Window) :
    readout v a q s '' carrier (W s) = (fun p => (p,shearVec p)) '' carrier S := by
  have hk : IsCompact S := by rw [← hw.initial]; exact hw.compact 0 ⟨le_rfl,zero_le_one⟩
  have hf : ContinuousOn (fun x => v s x - q s • axis) (W s) :=
    (hw.velocity s hs).sub continuousOn_const
  have hx : Continuous (fun x : Vec => x - a s • axis) := continuous_id.sub continuous_const
  have hc : ContinuousOn (readout v a q s) (W s) :=
    (hx.continuousOn.sub (continuousOn_const.smul hf)).prodMk hf
  exact same_image (f := readout v a q s) (g := fun p => (p,shearVec p))
    (hw.compact s hs) hk hc (continuous_id.prodMk shear_lip.continuous).continuousOn
    (fun _ hψ => invariant hw.law hp hs hψ)

theorem particle {x p : Vec} (h : readout v a q s x = (p,shearVec p)) :
    flow a s p = x ∧ shearVec p + q s • axis = v s x := by
  have hl := launch a q s x (v s x)
  change flight a q (readout v a q s x).1 (readout v a q s x).2 s = _ at hl
  rw [h] at hl
  exact ⟨congrArg (fun u => u.2.1) hl,congrArg (fun u => u.2.2) hl⟩

/-- The kinetic equation determines the whole graph on the support of each time slice. -/
theorem identify (hw : Evolution S W v b) (hp : Primitive b a q)
    (hs : s ∈ Window) :
    carrier (W s) = flow a s '' carrier S ∧ EqOn (v s) (field q s) (carrier (W s)) := by
  have he := measured_graph hw hp hs
  have graph (x : Vec) (hx : x ∈ carrier (W s)) : ∃ p ∈ carrier S,
      flow a s p = x ∧ shearVec p + q s • axis = v s x := by
    have hmem := mem_image_of_mem (readout v a q s) hx
    rw [he] at hmem
    obtain ⟨p,hp',e⟩ := hmem
    exact ⟨p,hp',particle e.symm⟩
  refine ⟨Subset.antisymm (fun x hx => ?_) ?_,fun x hx => ?_⟩
  · obtain ⟨p,hp',h,-⟩ := graph x hx
    exact ⟨p,hp',h⟩
  · rintro _ ⟨p,hp',rfl⟩
    have hmem : (p,shearVec p) ∈ readout v a q s '' carrier (W s) := by
      rw [he]
      exact ⟨p,hp',rfl⟩
    obtain ⟨x,hx,e⟩ := hmem
    rwa [(particle e).1]
  · obtain ⟨p,_,h,hv⟩ := graph x hx
    rw [← hv,← h,along]

end Duality

section Reduction

variable {S : Set Vec} {a q b : ℝ → ℝ} {s : ℝ}

theorem antiderivative (hc : Continuous b) : ∃ f : ℝ → ℝ,
    f 0 = 0 ∧ ContDiff ℝ 1 f ∧ ∀ t, HasDerivAt f (b t) t := by
  let f := fun t => ∫ u in (0:ℝ)..t, b u
  have hd (t : ℝ) : HasDerivAt f (b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨f,by simp [f],contDiff_one_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt,?_⟩,hd⟩
  rwa [show deriv f = b from funext fun t => (hd t).deriv]

theorem primitives (hc : ContinuousOn b Window) : ∃ a q, Primitive b a q := by
  let c := fun t : ℝ => (projIcc 0 1 zero_le_one t : ℝ)
  have hc' : Continuous (b ∘ c) :=
    hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun t =>
      (projIcc (0:ℝ) 1 zero_le_one t).property)
  obtain ⟨q,hq,hcq,hdq⟩ := antiderivative hc'
  obtain ⟨a,ha,hca,hda⟩ := antiderivative hcq.continuous
  refine ⟨a,q,ha,hq,hca,hcq,fun t _ => hda t,fun t ht => ?_⟩
  simpa only [Function.comp_apply,c,projIcc_of_mem zero_le_one ht] using hdq t

/-- The scalar response is a function of the current shift and the initial set. -/
def encode (t : ℝ) (r : ℝ × ℝ) : Configuration Vec ℝ :=
  (t • shear + r.1 • uniform,r.2)

def drive (S : Set Vec) (t : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  (r.2,(model S t (encode t r)).2)

theorem placement (a q : ℝ → ℝ) (t : ℝ) :
    ⇑(place (encode t (a t,q t))) = flow a t := by
  funext p
  exact (add_assoc p (t • shearVec p) (a t • axis)).symm

theorem response (S : Set Vec) (a q : ℝ → ℝ) (t : ℝ) :
    (drive S t (a t,q t)).2 = loadAt (fun s => flow a s '' S) t := by
  unfold loadAt
  rw [← (flow a t).image_frontier,← placement a q]
  rfl

theorem encode_lip (t : ℝ) (u v : ℝ × ℝ) : dist (encode t u) (encode t v) ≤ dist u v := by
  rw [Prod.dist_eq]
  refine max_le ((BoundedContinuousFunction.dist_le dist_nonneg).mpr ?_) ?_
  · intro p
    change dist (t • shearVec p + u.1 • axis) (t • shearVec p + v.1 • axis) ≤ _
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,unit_axis,mul_one,
      ← dist_eq_norm,Prod.dist_eq]
    exact le_max_left _ _
  · rw [Prod.dist_eq]
    exact le_max_right _ _

theorem drive_lip (S : Set Vec) : Spatial (drive S) 1 0 1 := by
  intro t ht
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have h := ((well_defined S).states t ht).dist_le_mul (encode t u) (encode t v)
  rw [NNReal.coe_one,one_mul,Prod.dist_eq] at h
  rw [NNReal.coe_one,one_mul,Prod.dist_eq]
  exact max_le (show dist u.2 v.2 ≤ dist u v by rw [Prod.dist_eq]; exact le_max_right _ _)
    ((max_le_iff.mp h).2.trans (encode_lip t u v))

theorem drive_cont (S : Set Vec) {r : ℝ → ℝ × ℝ} (hc : ContinuousOn r Window) :
    ContinuousOn (fun t => drive S t (r t)) Window := by
  have he : ContinuousOn (fun t => encode t (r t)) Window :=
    ((continuousOn_id.smul continuousOn_const).add (hc.fst.smul continuousOn_const)).prodMk hc.snd
  have hm := ((well_defined S).states 0 ⟨le_rfl,zero_le_one⟩).continuous
  exact hc.snd.prodMk (hm.comp_continuousOn he).snd

def reduced (S : Set Vec) (a q : ℝ → ℝ) :=
  Primitive (loadAt (fun s => flow a s '' S)) a q

theorem reduced_track (hp : reduced S a q) :
    Track (drive S) 0 1 (fun t => (a t,q t)) := by
  intro t ht
  exact ((hp.da t ht).prodMk ((hp.dq t ht).congr_deriv (response S a q t).symm)).hasDerivWithinAt

theorem equal_primitive {f g d : ℝ → ℝ} (hf : f 0 = 0)
    (hg : g 0 = 0) (hd : ∀ t ∈ Window, HasDerivWithinAt f (d t) Window t)
    (he : ∀ t ∈ Window, HasDerivAt g (d t) t) : EqOn f g Window := by
  intro t ht
  have h (u : ℝ) (hu : u ∈ Window) :
      HasDerivWithinAt (fun t => f t - g t) 0 Window u :=
    ((hd u hu).sub (he u hu).hasDerivWithinAt).congr_deriv (sub_self _)
  have hv := anchored h ht
  rw [hf,hg,sub_zero,sub_eq_zero] at hv
  exact hv

theorem reduced_exists (S : Set Vec) : ∃ a q, reduced S a q := by
  obtain ⟨r,h0,hr⟩ := exists_track zero_le_one (drive_lip S)
    (fun _ => drive_cont S continuousOn_const) (0,0)
  let b := fun t => (drive S t (r t)).2
  have hb : ContinuousOn b Window := (drive_cont S (exact_track hr).cont).snd
  obtain ⟨a,q,hp⟩ := primitives hb
  have hq : EqOn (fun t => (r t).2) q Window :=
    equal_primitive (congrArg Prod.snd h0) hp.q0
      (fun t ht => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hr t ht)) hp.dq
  have ha : EqOn (fun t => (r t).1) a Window :=
    equal_primitive (d := q) (congrArg Prod.fst h0) hp.a0
      (fun t ht => ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hr t ht)).congr_deriv (hq ht)) hp.da
  refine ⟨a,q,hp.a0,hp.q0,hp.ca,hp.cq,hp.da,fun t ht => (hp.dq t ht).congr_deriv ?_⟩
  have he : r t = (a t,q t) := Prod.ext (ha ht) (hq ht)
  unfold b
  rw [he,response]

end Reduction

section Classification

variable {S : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec} {b a q : ℝ → ℝ}

/-- The observable graph is rigid even if the reported shapes contain null sets. -/
def Represents (S : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec) (a q : ℝ → ℝ) :=
  ∀ t ∈ Window, carrier (W t) = flow a t '' carrier S ∧
    EqOn (v t) (field q t) (carrier (W t))

theorem load_cont (hp : Primitive b a q) : ContinuousOn b Window :=
  (contDiff_one_iff_deriv.mp hp.cq).2.continuousOn.congr (fun t ht => (hp.dq t ht).deriv.symm)

theorem transport_integral (hc : ∀ t ∈ Window, IsCompact (W t))
    (hr : Represents S W v a q) {t : ℝ} (ht : t ∈ Window) (f : Phase → ℝ) :
    (∫ x in W t, f (x,v t x)) = ∫ x in flow a t '' carrier S, f (x,field q t x) := by
  rw [setIntegral_congr_set (carrier_ae (hc t ht).isClosed).symm,← (hr t ht).1]
  apply setIntegral_congr_fun (carrier_closed _).measurableSet
  intro x hx
  simp only [(hr t ht).2 hx]

theorem classify (hc : ∀ t ∈ Window, IsCompact (W t))
    (hv : ∀ t ∈ Window, ContinuousOn (v t) (W t)) (h0 : W 0 = S) (hp : Primitive b a q) :
    TraceLaw S W v b ↔ Represents S W v a q := by
  refine ⟨fun hl t ht => identify ⟨hc,hv,h0,load_cont hp,hl⟩ hp ht,?_⟩
  intro hr s hs φ hφ
  have hk : IsCompact S := by rw [← h0]; exact hc 0 ⟨le_rfl,zero_le_one⟩
  have hm := forward (carrier_compact hk) (load_cont hp) hp s hs φ hφ
  have he : EqOn (fun t => ∫ x in W t, flux b v φ t x)
      (fun t => ∫ x in flow a t '' carrier S, flux b (field q) φ t x) (Ioc 0 s) :=
    fun t ht => transport_integral hc hr (t := t) ⟨ht.1.le,ht.2.trans hs.2⟩
      (fun y => fderiv ℝ φ (t,y) (1,y.2,b t • axis))
  refine ⟨hm.1.congr_fun he.symm measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he,hm.2,
    transport_integral hc hr hs (fun y => φ (s,y)),setIntegral_congr_set (carrier_ae hk.isClosed)]

theorem evolving (hk : IsCompact S) (hp : Primitive b a q) :
    Evolution S (fun t => flow a t '' S) (field q) b := by
  have h0 : ⇑(flow a 0) = id := funext (flow_zero hp)
  refine ⟨fun t _ => hk.image (flow a t).continuous,fun t _ => ?_,by rw [h0,image_id],
    load_cont hp,forward hk (load_cont hp) hp⟩
  exact (show Continuous (field q t) from shear_lip.continuous.add continuous_const).continuousOn

theorem carrier_motion (hk : IsCompact S) (hp : Primitive b a q) {t : ℝ} (ht : t ∈ Window) :
    carrier (flow a t '' S) = flow a t '' carrier S :=
  (identify (evolving hk hp) hp ht).1

/-- The feedback now reads the support of volume. Reported isolated points
may still move freely, but their trajectories no longer act on matter. -/
def supportLoad (W : ℝ → Set Vec) := loadAt (fun t => carrier (W t))

def Resolved (S : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec) :=
  Evolution S W v (supportLoad W)

def Material (S : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec) :=
  Weak S W v ∧ ∀ t ∈ Window, carrier (W t) = W t

theorem change_load {c : ℝ → ℝ} (hp : Primitive b a q) (h : EqOn b c Window) :
    Primitive c a q :=
  {hp with dq := fun t ht => (hp.dq t ht).congr_deriv (h ht)}

theorem resolved_solution (hk : IsCompact S) (hp : reduced (carrier S) a q) :
    Resolved S (fun t => flow a t '' S) (field q) := by
  apply evolving hk (change_load hp _)
  intro t ht
  simp only [supportLoad,loadAt,carrier_motion hk hp ht]

theorem resolved_reduction (hw : Resolved S W v) :
    ∃ a q, reduced (carrier S) a q ∧ Represents S W v a q := by
  obtain ⟨a,q,hp⟩ := primitives hw.force
  have hi : Represents S W v a q := fun t ht => identify hw hp ht
  refine ⟨a,q,change_load hp ?_,hi⟩
  intro t ht
  simp only [supportLoad,loadAt,(hi t ht).1]

theorem reduced_unique (hp : reduced S a q) {c d : ℝ → ℝ} (hk : reduced S c d) :
    EqOn (fun t => (a t,q t)) (fun t => (c t,d t)) Window :=
  EvolveMotion.unique (drive_lip S) (reduced_track hp) (reduced_track hk)
    (Prod.ext (hp.a0.trans hk.a0.symm) (hp.q0.trans hk.q0.symm))

theorem rigid (hw : Resolved S W v) (hp : reduced (carrier S) a q) :
    Represents S W v a q := by
  obtain ⟨c,d,hk,hi⟩ := resolved_reduction hw
  intro t ht
  have h := reduced_unique hk hp ht
  have ha : c t = a t := congrArg Prod.fst h
  have hq : d t = q t := congrArg Prod.snd h
  have hv : field d t = field q t := funext fun x => by simp only [field,hq]
  simpa only [flow,ha,hv] using hi t ht

theorem resolved_unique (hw : Resolved S W v) {V : ℝ → Set Vec} {u : ℝ → Vec → Vec}
    (hh : Resolved S V u) (t : ℝ) (ht : t ∈ Window) :
    carrier (W t) = carrier (V t) ∧ EqOn (v t) (u t) (carrier (W t)) := by
  obtain ⟨a,q,hp,hr⟩ := resolved_reduction hw
  obtain ⟨h1,h2⟩ := hr t ht
  obtain ⟨h3,h4⟩ := rigid hh hp t ht
  have he := h1.trans h3.symm
  rw [← he] at h4
  exact ⟨he,h2.trans h4.symm⟩

theorem all_compact (hk : IsCompact S) :
    ∃ W v, Resolved S W v ∧ ∀ V u, Resolved S V u → ∀ t ∈ Window,
      carrier (W t) = carrier (V t) ∧ EqOn (v t) (u t) (carrier (W t)) := by
  obtain ⟨a,q,hp⟩ := reduced_exists (carrier S)
  have hw := resolved_solution hk hp
  exact ⟨_,_,hw,fun _ _ => resolved_unique hw⟩

theorem material_resolved (hw : Material S W v) : Resolved S W v := by
  obtain ⟨a,q,hp⟩ := primitives hw.1.force
  have he : EqOn (loadAt W) (supportLoad W) Window := by
    intro t ht
    simp only [supportLoad,loadAt,hw.2 t ht]
  have hh := change_load hp he
  exact ⟨hw.1.compact,hw.1.velocity,hw.1.initial,load_cont hh,
    (classify hw.1.compact hw.1.velocity hw.1.initial hh).mpr
      (fun t ht => identify hw.1 hp ht)⟩

theorem material_unique (hw : Material S W v) {V : ℝ → Set Vec} {u : ℝ → Vec → Vec}
    (hh : Material S V u) (t : ℝ) (ht : t ∈ Window) :
    W t = V t ∧ EqOn (v t) (u t) (W t) := by
  have h := resolved_unique (material_resolved hw) (material_resolved hh) t ht
  rwa [hw.2 t ht,hh.2 t ht] at h

/-- Exact existence criterion for the unmodified weak law in the material class. -/
theorem material_iff (S : Set Vec) :
    (∃ W v, Material S W v ∧ ∀ V u, Material S V u → ∀ t ∈ Window,
      W t = V t ∧ EqOn (v t) (u t) (W t)) ↔ IsCompact S ∧ carrier S = S := by
  constructor
  · rintro ⟨W,v,hw,-⟩
    rw [← hw.1.initial]
    exact ⟨hw.1.compact 0 ⟨le_rfl,zero_le_one⟩,hw.2 0 ⟨le_rfl,zero_le_one⟩⟩
  · rintro ⟨hk,hs⟩
    obtain ⟨a,q,hp⟩ := reduced_exists S
    have hw : Material S (fun t => flow a t '' S) (field q) :=
      ⟨evolving hk hp, fun t ht => by rw [carrier_motion hk hp ht,hs]⟩
    exact ⟨_,_,hw,fun _ _ => material_unique hw⟩

end Classification

section Mechanics

variable {S : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec} {a q b c : ℝ → ℝ}

theorem observed_force (hne : (carrier S).Nonempty)
    (hb : Evolution S W v b) (hc : Evolution S W v c) : EqOn b c Window := by
  obtain ⟨a,q,hq⟩ := primitives hb.force
  obtain ⟨d,r,hr⟩ := primitives hc.force
  have he : EqOn q r Window := by
    intro t ht
    obtain ⟨hw,hu⟩ := identify hb hq ht
    obtain ⟨x,hx⟩ : (carrier (W t)).Nonempty := hw.symm ▸ hne.image (flow a t)
    have hv := (hu hx).symm.trans ((identify hc hr ht).2 hx)
    have hh := congrFun hv 0
    simpa [field,axis] using hh
  intro t ht
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
    (hq.dq t ht).hasDerivWithinAt ((hr.dq t ht).hasDerivWithinAt.congr_of_mem he ht)

theorem force_test (hne : (carrier S).Nonempty) (hw : Weak S W v) :
    Resolved S W v ↔ EqOn (loadAt W) (supportLoad W) Window := by
  refine ⟨fun h => observed_force hne hw h,fun he => ?_⟩
  obtain ⟨a,q,hp⟩ := primitives hw.force
  have hh := change_load hp he
  exact ⟨hw.compact,hw.velocity,hw.initial,load_cont hh,
    (classify hw.compact hw.velocity hw.initial hh).mpr
      (fun t ht => identify hw hp ht)⟩

def embedding (a q : ℝ → ℝ) (t : ℝ) := encode t (a t,q t)

theorem material_ode (hp : reduced S a q) : Solves (model S) 0 1 0 (embedding a q) := by
  refine ⟨Prod.ext ?_ hp.q0,?_⟩
  · ext p j
    simp [embedding,encode,hp.a0]
  intro t ht
  have hd := (((hasDerivAt_id' t).smul_const shear).add
    ((hp.da t ht).smul_const uniform)).prodMk (hp.dq t ht)
  rw [one_smul] at hd
  apply hd.hasDerivWithinAt.congr_deriv
  refine Prod.ext ?_ (response S a q t).symm
  apply BoundedContinuousFunction.ext
  intro p
  change shearVec p + q t • axis = field q t (place (encode t (a t,q t)) p)
  rw [placement,along]

theorem material_equations (hw : Resolved S W v) :
    ∃ a q, Represents S W v a q ∧ Solves (model (carrier S)) 0 1 0 (embedding a q) ∧
      (∀ U : Set Vec, MeasurableSet U → IsCompact (closure U) →
        Equations.Pressureless (carrier S) U (embedding a q)) ∧
      (∀ t ∈ Window, ∀ p : Vec, |p 2| < 1 →
        Solid.gradient (configuration (embedding a q)) t p 1 2 = t/2 ∧
        jac (Solid.gradient (configuration (embedding a q)) t p) = 1) ∧
      (Supported (carrier S) → ∀ t ∈ Window, Bound (carrier S) (embedding a q) t) := by
  obtain ⟨a,q,hp,hr⟩ := resolved_reduction hw
  have hz := material_ode hp
  refine ⟨a,q,hr,hz,fun U m h => Equations.pressureless hz m h,fun t ht p h =>
    (strain hz ht h).2,fun hs t ht => ?_⟩
  obtain ⟨z,_,hu,hb⟩ := guarantee hs
  have he := hu _ hz ht
  have hv : speed (model (carrier S)) (embedding a q) t = speed (model (carrier S)) z t := by
    funext x
    rw [speed,speed,he]
  unfold Bound
  rw [hv,← he]
  exact hb t ht

end Mechanics

section Sampling

open Metric
open scoped symmDiff

variable {S P U V : Set Vec} {ρ t δ ε : ℝ} {W : ℝ → Set Vec}
  {v : ℝ → Vec → Vec} {y d : ℝ → ℝ × ℝ}

/-- A two-sided covering certificate for a point cloud, without a mesh ordering. -/
structure Cover (U V : Set Vec) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  left : ∀ x ∈ U, ∃ z ∈ V, dist x z ≤ ρ
  right : ∀ z ∈ V, ∃ x ∈ U, dist z x ≤ ρ

def scan (P : Set Vec) (t : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  (r.2, infDist axis (place (encode t r) '' P))

theorem flow_space (ht : t ∈ Window) (r : ℝ × ℝ) (x z : Vec) :
    dist (place (encode t r) x) (place (encode t r) z) ≤ 3/2 * dist x z := by
  change dist (x + (t • shearVec x + r.1 • axis)) (z + (t • shearVec z + r.1 • axis)) ≤ _
  apply (dist_add_add_le _ _ _ _).trans
  rw [dist_add_right,dist_eq_norm (t • _),← smul_sub,norm_smul,Real.norm_of_nonneg ht.1,
    ← dist_eq_norm]
  have h := shear_lip.dist_le_mul x z
  norm_num at h
  linarith only [h,mul_le_of_le_one_left (dist_nonneg (x := shearVec x) (y := shearVec z)) ht.2]

theorem probe_cover (h : ∀ x ∈ U, ∃ z ∈ V, dist x z ≤ ρ)
    (ht : t ∈ Window) (r : ℝ × ℝ) (hn : U.Nonempty) :
    (scan V t r).2 ≤ (scan U t r).2 + 3/2*ρ := by
  let F := place (encode t r)
  change infDist axis (F '' V) ≤ infDist axis (F '' U) + 3/2*ρ
  by_contra! hh
  obtain ⟨_,⟨x,hx,rfl⟩,hh'⟩ :=
    (infDist_lt_iff (hn.image F)).mp (lt_sub_iff_add_lt.mpr hh)
  obtain ⟨z,hz,hxz⟩ := h x hx
  have hb : dist (F x) (F z) ≤ 3/2*ρ :=
    (flow_space ht r x z).trans (mul_le_mul_of_nonneg_left hxz (by norm_num))
  have hu := infDist_le_dist_of_mem (x := axis) (mem_image_of_mem F hz)
  exact not_le_of_gt (lt_sub_iff_add_lt.mp hh')
    ((hu.trans (dist_triangle _ (F x) _)).trans (add_le_add le_rfl hb))

theorem scan_bound (h : Cover U V ρ) (ht : t ∈ Window) (r : ℝ × ℝ) :
    dist (scan V t r) (scan U t r) ≤ 3/2*ρ := by
  have hn := h.nonneg
  rcases U.eq_empty_or_nonempty with he | hu
  · have hv : V = ∅ := Set.eq_empty_of_subset_empty fun z hz => by
      obtain ⟨x,hx,-⟩ := h.right z hz
      rw [he] at hx
      exact hx
    rw [he,hv,dist_self]
    positivity
  have hv : V.Nonempty := by
    obtain ⟨x,hx⟩ := hu
    obtain ⟨z,hz,-⟩ := h.left x hx
    exact ⟨z,hz⟩
  rw [Prod.dist_eq]
  refine max_le (by change dist r.2 r.2 ≤ _;rw [dist_self];positivity) ?_
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (probe_cover h.left ht r hu),
    sub_le_iff_le_add'.mpr (probe_cover h.right ht r hv)⟩

def radius (δ ε ρ t : ℝ) := δ * Real.exp t + (ε + 3/2*ρ) * (Real.exp t - 1)

theorem state_error {a q : ℝ → ℝ} (hp : reduced S a q)
    (h : Cover (frontier S) P ρ) (hy : Approx (scan P) 0 1 y d ε)
    (hd : dist ((0,0) : ℝ × ℝ) (y 0) ≤ δ) (ht : t ∈ Window) :
    dist (a t,q t) (y t) ≤ radius δ ε ρ t := by
  have hu : Approx (drive S) 0 1 y d (ε+3/2*ρ) :=
    change_velocity hy (fun _ hs => scan_bound h (Ico_subset_Icc_self hs) _)
  have hi : dist (a 0,q 0) (y 0) ≤ δ := by rwa [hp.a0,hp.q0]
  have he := EvolveMotion.error (drive_lip S) (reduced_track hp) hu hi ht
  simpa only [NNReal.coe_one,gronwallBound_of_K_ne_0 one_ne_zero,sub_zero,one_mul,div_one,radius]
    using he

/-- A geometric label can only disagree inside the computable boundary band.
The numerical state carries only the shift and the velocity offset. -/
def Estimate (A : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec) (a : ℝ → ℝ)
    (y : ℝ → ℝ × ℝ) (P : Set Vec) (t R ρ : ℝ) :=
  let Y := flow (fun s => (y s).1) t
  let V := field (fun s => (y s).2) t
  (∀ p, dist (flow a t p) (Y p) ≤ R) ∧
  (∀ x ∈ carrier (W t), dist (v t x) (V x) ≤ R) ∧
  dist (supportLoad W t) (scan P t (y t)).2 ≤ R + 3/2*ρ ∧
  hausdorffDist (frontier (carrier (W t))) (frontier (Y '' A)) ≤ R ∧
  (∀ x ∉ band (Y '' A) R, x ∈ carrier (W t) ↔ x ∈ Y '' A) ∧
  volume (carrier (W t) ∆ (Y '' A)) ≤ volume (band (Y '' A) R)

theorem estimate {a q : ℝ → ℝ} {R : ℝ} (hr : Represents S W v a q)
    (h : Cover (frontier (carrier S)) P ρ) (ht : t ∈ Window)
    (he : dist (a t,q t) (y t) ≤ R) : Estimate (carrier S) W v a y P t R ρ := by
  let Y := flow (fun s => (y s).1) t
  have hh := he
  rw [Prod.dist_eq] at hh
  have hx (p : Vec) : dist (flow a t p) (Y p) ≤ R := by
    change dist (p + t • shearVec p + a t • axis) (p + t • shearVec p + (y t).1 • axis) ≤ _
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,unit_axis,mul_one,← dist_eq_norm]
    exact (max_le_iff.mp hh).1
  obtain ⟨hw,hv⟩ := hr t ht
  refine ⟨hx,fun x hm => ?_,?_,?_,?_,?_⟩
  · rw [hv hm]
    change dist (shearVec x + q t • axis) (shearVec x + (y t).2 • axis) ≤ _
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,unit_axis,mul_one,← dist_eq_norm]
    exact (max_le_iff.mp hh).2
  · have hb := (drive_lip (carrier S) t ht).dist_le_mul (a t,q t) (y t)
    rw [NNReal.coe_one,one_mul] at hb
    have hs := scan_bound h ht (y t)
    rw [dist_comm] at hs
    have hk := (dist_triangle _ (drive (carrier S) t (y t)) _).trans
      (add_le_add (hb.trans he) hs)
    rw [Prod.dist_eq] at hk
    have ee := (max_le_iff.mp hk).2
    rw [response] at ee
    simpa only [supportLoad,loadAt,hw] using ee
  · rw [hw]
    exact frontier_distance hx _
  · rw [hw]
    exact fun x hu => outside_band hx hu
  · rw [hw]
    exact phase_measure volume hx _

theorem field_certificate (hw : Resolved S W v) (h : Cover (frontier (carrier S)) P ρ)
    (hy : Approx (scan P) 0 1 y d ε) (hd : dist ((0,0) : ℝ × ℝ) (y 0) ≤ δ) :
    ∃ a q, Represents S W v a q ∧
      ∀ t ∈ Window, Estimate (carrier S) W v a y P t (radius δ ε ρ t) ρ := by
  obtain ⟨a,q,hp,hr⟩ := resolved_reduction hw
  exact ⟨a,q,hr,fun _ ht => estimate hr h ht (state_error hp h hy hd ht)⟩

end Sampling

section Evaluation

open Metric
variable {S : Set Vec} {t : ℝ} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}

/-- A pair of dimensionless polynomials with rational coefficients. -/
def polyShift (t : ℝ) := shift t - t^8/40320 + t^10/3628800
def polySpeed (t : ℝ) := drift t + t^9/362880 - t^11/39916800
def polyState (t : ℝ) := (polyShift t,polySpeed t)
def polyRate (t : ℝ) := (polySpeed t + t^11/39916800,1 - polyShift t)

theorem poly_derivative (t : ℝ) : HasDerivAt polyState (polyRate t) t := by
  have ha : HasDerivAt polyShift (polySpeed t + t^11/39916800) t := by
    apply (((offset_deriv t).sub ((hasDerivAt_pow 8 t).div_const 40320)).add
      ((hasDerivAt_pow 10 t).div_const 3628800)).congr_deriv
    unfold polySpeed drift rate
    norm_num
    ring
  have hq : HasDerivAt polySpeed (1-polyShift t) t := by
    apply (((drift_deriv t).add ((hasDerivAt_pow 9 t).div_const 362880)).sub
      ((hasDerivAt_pow 11 t).div_const 39916800)).congr_deriv
    unfold polyShift
    norm_num
    ring
  exact ha.prodMk hq

theorem poly_clearance (H : Supported S) (ht : t ∈ Window) :
    (drive S t (polyState t)).2 = 1 - polyShift t := by
  have hu : polyShift t ≤ 1 := by
    have he : t^10 ≤ t^8 := pow_le_pow_of_le_one ht.1 ht.2 (by decide)
    unfold polyShift
    linarith only [he,offset_bound ht,show 0 ≤ t^8 by positivity]
  change (drive S t (polyShift t,polySpeed t)).2 = _
  rw [response]
  change infDist axis (frontier (flow polyShift t '' S)) = _
  rw [← Homeomorph.image_frontier]
  have h0 := mem_image_of_mem (flow polyShift t) H.touches
  have hz : flow polyShift t 0 = polyShift t • axis := by
    change (0:Vec) + t • shearVec 0 + _ = _
    simp [shearVec,clip]
  apply le_antisymm
  · refine (infDist_le_dist_of_mem h0).trans ?_
    rw [hz,dist_eq_norm,← one_smul ℝ axis,smul_smul,mul_one,← sub_smul,
      norm_smul,unit_axis,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr hu)]
  · apply (le_infDist ⟨_,h0⟩).mpr
    rintro _ ⟨p,hp,rfl⟩
    have he : flow polyShift t p 0 = p 0 + polyShift t := by
      change (p + t • shearVec p + polyShift t • axis) 0 = _
      simp +decide [shearVec,transverse,axis,Pi.single_apply]
    rw [dist_eq_norm]
    apply le_trans _ (norm_le_pi_norm _ 0)
    rw [Pi.sub_apply,he,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    have ha : axis 0 = 1 := by simp [axis]
    linarith only [ha,H.behind p hp]

theorem poly_residual (H : Supported S) :
    Approx (drive S) 0 1 polyState polyRate (1/39916800) where
  cont := fun t _ => (poly_derivative t).continuousAt.continuousWithinAt
  deriv t _ := (poly_derivative t).hasDerivWithinAt
  residual t ht := by
    rw [Prod.dist_eq,poly_clearance H (Ico_subset_Icc_self ht)]
    change max (dist (polySpeed t + t^11/39916800) (polySpeed t))
      (dist (1-polyShift t) (1-polyShift t)) ≤ _
    rw [dist_self,Real.dist_eq,add_sub_cancel_left,abs_of_nonneg]
    · exact max_le (div_le_div_of_nonneg_right (pow_le_one₀ ht.1 ht.2.le) (by norm_num))
        (by norm_num)
    · have hn := ht.1
      positivity

theorem poly_bound (ht : t ∈ Window) :
    gronwallBound 0 1 (1/39916800) (t-0) ≤ 1/23000000 := by
  have he : Real.exp 1 ≤ 273/100 := by
    refine (Real.exp_bound' (x := 1) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have he' := (Real.exp_le_exp.mpr ht.2).trans he
  simp only [gronwallBound_of_K_ne_0 one_ne_zero,zero_mul,zero_add,div_one,sub_zero,one_mul]
  linarith only [he']

theorem polynomial_certificate (hw : Resolved S W v) (H : Supported (carrier S)) :
    ∃ a q, Represents S W v a q ∧ ∀ t ∈ Window,
      Estimate (carrier S) W v a polyState (frontier (carrier S)) t (1/23000000) 0 := by
  obtain ⟨a,q,hp,hr⟩ := resolved_reduction hw
  refine ⟨a,q,hr,fun t ht => ?_⟩
  have hi : dist (a 0,q 0) (polyState 0) ≤ 0 := by
    simp [hp.a0,hp.q0,polyState,polyShift,polySpeed,shift,drift]
  have hb := EvolveMotion.error (drive_lip _) (reduced_track hp) (poly_residual H) hi ht
  have h : Cover (frontier (carrier S)) (frontier (carrier S)) 0 :=
    ⟨le_rfl,fun x hx => ⟨x,hx,(dist_self x).le⟩,fun x hx => ⟨x,hx,(dist_self x).le⟩⟩
  exact estimate hr h ht (hb.trans (poly_bound ht))

end Evaluation

/-! A family with the same initial graph and a moving isolated point. -/
namespace Ghost
open Metric

section Family

def box : Set Vec := closedBall (-axis) 1
def tip (θ t : ℝ) := (1-θ)*t + θ*t^2
def offset (θ t : ℝ) := (1-θ)*(t^2/2-t^3/6) + θ*(t^2/2-t^4/12)
def impulse (θ t : ℝ) := (1-θ)*(t-t^2/2) + θ*(t-t^3/3)
def region (θ t : ℝ) := insert (tip θ t • axis) (flow (offset θ) t '' box)

theorem box_data : IsCompact box ∧ 0 < volume box ∧ closure (interior box) = box ∧
    (0:Vec) ∈ box ∧ ∀ p ∈ box, p 0 ≤ 0 := by
  refine ⟨isCompact_closedBall _ _, (measure_ball_pos volume (-axis) zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall),?_,?_,?_⟩
  · rw [box,interior_closedBall _ one_ne_zero,closure_ball _ one_ne_zero]
  · rw [box,mem_closedBall,dist_zero_left,norm_neg,unit_axis]
  · intro p hp
    rw [box,mem_closedBall,dist_eq_norm,sub_neg_eq_add] at hp
    have h := (norm_le_pi_norm _ 0).trans hp
    rw [Pi.add_apply,Real.norm_eq_abs] at h
    have ha : axis 0 = 1 := by simp [axis]
    linarith only [le_abs_self (p 0 + axis 0),h,ha]

variable {θ t : ℝ}

theorem kinematics (θ : ℝ) :
    Primitive (fun t => 1 - tip θ t) (offset θ) (impulse θ) where
  a0 := by simp [offset]
  q0 := by simp [impulse]
  ca := by
    have u : ContDiff ℝ 1 (fun t : ℝ => t) := contDiff_id
    have w := (u.pow 2).div_const 2
    exact (contDiff_const.mul (w.sub ((u.pow 3).div_const 6))).add
      (contDiff_const.mul (w.sub ((u.pow 4).div_const 12)))
  cq := by
    have u : ContDiff ℝ 1 (fun t : ℝ => t) := contDiff_id
    exact (contDiff_const.mul (u.sub ((u.pow 2).div_const 2))).add
      (contDiff_const.mul (u.sub ((u.pow 3).div_const 3)))
  da t _ := by
    have u := (hasDerivAt_pow 2 t).div_const 2
    exact (((u.sub ((hasDerivAt_pow 3 t).div_const 6)).const_mul (1-θ)).add
      ((u.sub ((hasDerivAt_pow 4 t).div_const 12)).const_mul θ)).congr_deriv
      (by unfold impulse; norm_num; ring)
  dq t _ := by
    have u := hasDerivAt_id' t
    exact (((u.sub ((hasDerivAt_pow 2 t).div_const 2)).const_mul (1-θ)).add
      ((u.sub ((hasDerivAt_pow 3 t).div_const 3)).const_mul θ)).congr_deriv
      (by unfold tip; norm_num; ring)

theorem bounds (hθ : θ ∈ Window) (ht : t ∈ Window) :
    offset θ t ≤ tip θ t ∧ tip θ t ≤ 1 := by
  have hn := ht.1
  have h2 : t^2 ≤ t := by nlinarith only [hn,ht.2]
  have h3 : 0 ≤ t^3 := by positivity
  have h4 : 0 ≤ t^4 := by positivity
  have ha : t^2/2-t^3/6 ≤ t := by linarith only [h2,h3,hn]
  have hb : t^2/2-t^4/12 ≤ t^2 := by linarith only [h4,sq_nonneg t]
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left hb hθ.1),?_⟩
  unfold tip
  linarith only [mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hθ.2),
    mul_le_mul_of_nonneg_left (h2.trans ht.2) hθ.1]

theorem behind (hθ : θ ∈ Window) (ht : t ∈ Window) (x : Vec) (hx : x ∈ region θ t) :
    x 0 ≤ tip θ t := by
  rcases hx with rfl | ⟨p,hp,rfl⟩
  · simp [axis]
  · have he : flow (offset θ) t p 0 = p 0 + offset θ t := by
      change (p + t • shearVec p + offset θ t • axis) 0 = _
      simp +decide [shearVec,transverse,axis,Pi.single_apply]
    rw [he]
    linarith only [box_data.2.2.2.2 p hp,(bounds hθ ht).1]

theorem compact (θ t : ℝ) : IsCompact (region θ t) :=
  (box_data.1.image (flow (offset θ) t).continuous).insert _

theorem touches (hθ : θ ∈ Window) (ht : t ∈ Window) :
    tip θ t • axis ∈ frontier (region θ t) := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (mem_insert _ _),Metric.mem_closure_iff.mpr ?_⟩
  intro r hr
  refine ⟨tip θ t • axis + (r/2) • axis,?_,?_⟩
  · intro hx
    have hn := behind hθ ht _ hx
    simp [axis] at hn
    linarith
  · rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,unit_axis,mul_one,Real.norm_of_nonneg (by positivity)]
    linarith

theorem load_formula (hθ : θ ∈ Window) (ht : t ∈ Window) :
    loadAt (region θ) t = 1-tip θ t := by
  have h := touches hθ ht
  unfold loadAt
  apply le_antisymm
  · refine (infDist_le_dist_of_mem h).trans ?_
    rw [dist_eq_norm,← one_smul ℝ axis,smul_smul,mul_one,← sub_smul,
      norm_smul,unit_axis,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr (bounds hθ ht).2)]
  · apply (le_infDist ⟨_,h⟩).mpr
    intro x hx
    rw [dist_eq_norm]
    apply le_trans _ (norm_le_pi_norm _ 0)
    rw [Pi.sub_apply,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    have ha : axis 0 = 1 := by simp [axis]
    linarith only [ha,behind hθ ht x ((compact θ t).isClosed.frontier_subset hx)]

theorem same_initial (θ : ℝ) :
    region θ 0 = box ∧ field (impulse θ) 0 = shearVec := by
  have h : ⇑(flow (offset θ) 0) = id := funext (flow_zero (kinematics θ))
  refine ⟨?_,field_zero (kinematics θ)⟩
  rw [region,h,image_id,show tip θ 0 = 0 by simp [tip],zero_smul,
    insert_eq_of_mem box_data.2.2.2.1]

theorem invisible (θ t : ℝ) (f : Vec → ℝ) :
    (∫ x in region θ t, f x) = ∫ x in flow (offset θ) t '' box, f x :=
  setIntegral_congr_set (insert_ae_eq_self _ _)

theorem family (hθ : θ ∈ Window) : Weak box (region θ) (field (impulse θ)) := by
  have hr : Continuous (tip θ) :=
    (continuous_const.mul continuous_id').add (continuous_const.mul (continuous_id'.pow 2))
  have hc : ContinuousOn (loadAt (region θ)) Window :=
    (continuous_const.sub hr).continuousOn.congr (fun _ ht => load_formula hθ ht)
  have hp : Primitive (loadAt (region θ)) (offset θ) (impulse θ) :=
    { kinematics θ with
      dq := fun t ht => by rw [load_formula hθ ht]; exact (kinematics θ).dq t ht }
  refine ⟨fun t _ => compact θ t,fun t _ =>
    (show Continuous (field (impulse θ) t) from shear_lip.continuous.add
      continuous_const).continuousOn,(same_initial θ).1,hc,?_⟩
  intro s hs φ hφ
  simp only [invisible]
  exact forward box_data.1 hc hp s hs φ hφ

theorem fluid_neighborhood (hθ : θ ∈ Window) :
    flow (offset θ) 1 '' box ∈ 𝓝 (0:Vec) := by
  rw [← mem_interior_iff_mem_nhds,← Homeomorph.image_interior]
  refine ⟨-(offset θ 1 • axis),?_,?_⟩
  · rw [box,interior_closedBall _ one_ne_zero,mem_ball,dist_eq_norm,neg_sub_neg,
      ← one_smul ℝ axis,smul_smul,mul_one,← sub_smul,norm_smul,unit_axis,mul_one,Real.norm_eq_abs]
    unfold offset
    rw [abs_lt]
    constructor <;> linarith only [hθ.1,hθ.2]
  · have h : shearVec (-(offset θ 1 • axis)) = 0 := by
      simp +decide [shearVec,transverse,axis,Pi.single_apply,clip]
    change -(offset θ 1 • axis) + (1:ℝ) • shearVec (-(offset θ 1 • axis)) + offset θ 1 • axis = _
    rw [h,smul_zero,add_zero,neg_add_cancel]

theorem common_volume (hθ : θ ∈ Window) {η : ℝ} (hη : η ∈ Window) :
    0 < volume (region θ 1 ∩ region η 1) :=
  volume.measure_pos_of_mem_nhds (Filter.inter_mem
    (Filter.mem_of_superset (fluid_neighborhood hθ) (subset_insert _ _))
    (Filter.mem_of_superset (fluid_neighborhood hη) (subset_insert _ _)))

theorem terminal_gap (θ η : ℝ) (x : Vec) :
    field (impulse θ) 1 x 0 - field (impulse η) 1 x 0 = (θ-η)/6 ∧
    dist (field (impulse θ) 1 x) (field (impulse η) 1 x) = |θ-η|/6 := by
  have h : impulse θ 1 - impulse η 1 = (θ-η)/6 := by unfold impulse; ring
  constructor
  · simp only [field,Pi.add_apply,add_sub_add_left_eq_sub,Pi.smul_apply,smul_eq_mul,
      show axis 0 = 1 by simp [axis],mul_one,h]
  · rw [field,field,dist_add_left,dist_eq_norm,← sub_smul,h,norm_smul,unit_axis,mul_one,
      Real.norm_eq_abs,abs_div,abs_of_pos (show (0:ℝ)<6 by norm_num)]

theorem obstruction (u : Vec → Vec) :
    Weak box (region 0) (field (impulse 0)) ∧ Weak box (region 1) (field (impulse 1)) ∧
    0 < volume (region 0 1 ∩ region 1 1) ∧
    ∀ x ∈ region 0 1 ∩ region 1 1,
      field (impulse 1) 1 x 0 - field (impulse 0) 1 x 0 = 1/6 ∧
      1/12 ≤ max (dist (u x) (field (impulse 0) 1 x)) (dist (u x) (field (impulse 1) 1 x)) := by
  have h0 : (0:ℝ) ∈ Window := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Window := ⟨zero_le_one,le_rfl⟩
  refine ⟨family h0,family h1,common_volume h0 h1,?_⟩
  intro x _
  obtain ⟨hs,hd⟩ := terminal_gap 1 0 x
  rw [sub_zero] at hs hd
  rw [abs_one] at hd
  refine ⟨hs,?_⟩
  have ht := dist_triangle (field (impulse 1) 1 x) (u x) (field (impulse 0) 1 x)
  rw [hd,dist_comm _ (u x)] at ht
  have hx := le_max_left (dist (u x) (field (impulse 0) 1 x)) (dist (u x) (field (impulse 1) 1 x))
  have hy := le_max_right (dist (u x) (field (impulse 0) 1 x)) (dist (u x) (field (impulse 1) 1 x))
  linarith only [ht,hx,hy]

end Family

section Terminal

variable {θ t : ℝ}

theorem visible (hθ : θ ∈ Window) (ht : t ∈ Window) :
    closure (interior (region θ t)) = flow (offset θ) t '' box := by
  have h : closure (interior (flow (offset θ) t '' box)) = flow (offset θ) t '' box := by
    rw [← Homeomorph.image_interior,← Homeomorph.image_closure,box_data.2.2.1]
  apply Subset.antisymm
  · apply closure_minimal _ (box_data.1.image (flow (offset θ) t).continuous).isClosed
    intro x hx
    rcases mem_insert_iff.mp (interior_subset hx) with rfl | hp
    · exact ((touches hθ ht).2 hx).elim
    · exact hp
  · exact h.ge.trans (closure_mono (interior_mono (subset_insert _ _)))

theorem bulk_coordinate (θ t : ℝ) (x : Vec) (hx : x ∈ flow (offset θ) t '' box) :
    x 0 ≤ offset θ t := by
  obtain ⟨p,hp,rfl⟩ := hx
  change (p + t • shearVec p + offset θ t • axis) 0 ≤ _
  simpa +decide [shearVec,transverse,axis,Pi.single_apply] using box_data.2.2.2.2 p hp

theorem isolated_tip (hθ : θ ∈ Window) :
    axis ∈ region θ 1 ∧ axis ∉ closure (interior (region θ 1)) := by
  have h1 : (1:ℝ) ∈ Window := ⟨zero_le_one,le_rfl⟩
  rw [visible hθ h1]
  constructor
  · rw [region,show tip θ 1 = 1 by unfold tip; ring,one_smul]
    exact mem_insert _ _
  · intro hx
    have he := bulk_coordinate θ 1 axis hx
    rw [show axis 0 = 1 by simp [axis]] at he
    unfold offset at he
    linarith only [he,hθ.2]

/-- On the last slice the two regions even share the added point, yet
their difference contains an open set in the fluid. -/
theorem shape_gap : 0 < volume (region 1 1 \ region 0 1) := by
  let y := ((3:ℝ)/8) • axis
  have hi : y ∈ interior (region 1 1) := by
    apply interior_mono (subset_insert _ _)
    rw [← Homeomorph.image_interior]
    let p := -((1:ℝ)/24) • axis
    refine ⟨p,?_,?_⟩
    · rw [box,interior_closedBall _ one_ne_zero,mem_ball,dist_eq_norm,sub_neg_eq_add]
      have h : p + axis = ((23:ℝ)/24) • axis := by
        unfold p
        rw [show (23:ℝ)/24 = -(1/24)+1 by norm_num,add_smul,one_smul]
      rw [h,norm_smul,unit_axis,Real.norm_of_nonneg (by norm_num)]
      norm_num
    · have h : shearVec p = 0 := by
        simp +decide [p,shearVec,transverse,axis,Pi.single_apply,clip]
      change p + (1:ℝ) • shearVec p + offset 1 1 • axis = _
      rw [h,smul_zero,add_zero]
      unfold p y offset
      rw [← add_smul]
      norm_num
  have ho : y ∉ region 0 1 := by
    intro hy
    rcases mem_insert_iff.mp hy with he | hp
    · have e := congrFun he 0
      norm_num [y,tip,axis] at e
    · have e := bulk_coordinate 0 1 y hp
      norm_num [y,axis,offset] at e
  exact volume.measure_pos_of_mem_nhds (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hi)
    ((compact 0 1).isClosed.isOpen_compl.mem_nhds ho))

/-- One reconstruction, valid for every member on its own moving region.
Exceptional null sets may differ between members. -/
def radii : Set ℝ := {r | ∃ u : Vec → Vec, ∀ θ ∈ Window,
  ∀ᵐ x ∂volume.restrict (region θ 1), dist (u x) (field (impulse θ) 1 x) ≤ r}

theorem sharp : IsLeast radii (1/12) := by
  constructor
  · refine ⟨field (impulse (1/2)) 1,fun θ hθ => Filter.Eventually.of_forall ?_⟩
    intro x
    rw [(terminal_gap _ _ x).2]
    have h : |(1:ℝ)/2-θ| ≤ 1/2 := abs_le.mpr
      ⟨by linarith only [hθ.2],by linarith only [hθ.1]⟩
    linarith only [h]
  · rintro r ⟨u,hu⟩
    let D := region 0 1 ∩ region 1 1
    have h0 : (0:ℝ) ∈ Window := ⟨le_rfl,zero_le_one⟩
    have h1 : (1:ℝ) ∈ Window := ⟨zero_le_one,le_rfl⟩
    have hp : 0 < volume D := common_volume h0 h1
    haveI : (ae (volume.restrict D)).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hp.ne')
    have hm : ∀ᵐ x ∂volume.restrict D, x ∈ D :=
      ae_restrict_mem ((compact 0 1).measurableSet.inter (compact 1 1).measurableSet)
    obtain ⟨x,hx,hv,hw⟩ := (hm.and
      ((ae_restrict_of_ae_restrict_of_subset inter_subset_left (hu 0 h0)).and
       (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hu 1 h1)))).exists
    exact ((obstruction u).2.2.2 x hx).2.trans (max_le hv hw)

end Terminal

section Regularity

variable {θ s t : ℝ}

theorem tip_lipschitz (hθ : θ ∈ Window) (hs : s ∈ Window) (ht : t ∈ Window) :
    dist (tip θ s • axis) (tip θ t • axis) ≤ 2 * dist s t := by
  rw [dist_eq_norm,← sub_smul,norm_smul,unit_axis,mul_one,dist_eq_norm]
  apply (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun u => 1-θ+θ*2*u) _ _ ht hs
  · intro u _
    exact ((((hasDerivAt_id' u).const_mul (1-θ)).add
      ((hasDerivAt_pow 2 u).const_mul θ)).congr_deriv (by norm_num; ring)).hasDerivWithinAt
  · intro u hu
    change ‖1-θ+θ*2*u‖ ≤ (2:ℝ)
    rw [Real.norm_eq_abs,abs_le]
    have h := mul_nonneg hθ.1 hu.1
    have k := mul_le_mul_of_nonneg_left hu.2 hθ.1
    constructor <;> linarith only [h,k,hθ.2]

theorem impulse_bound (hθ : θ ∈ Window) (ht : t ∈ Window) : ‖impulse θ t‖ ≤ 1 := by
  have h0 : (0:ℝ) ∈ Window := ⟨le_rfl,zero_le_one⟩
  have hb (u : ℝ) (hu : u ∈ Window) : ‖1-tip θ u‖ ≤ 1 := by
    have h : 0 ≤ tip θ u := add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hu.1)
      (mul_nonneg hθ.1 (sq_nonneg u))
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (bounds hθ hu).2)]
    linarith only [h]
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := impulse θ) (f' := fun u => 1-tip θ u)
    (fun u hu => ((kinematics θ).dq u hu).hasDerivWithinAt) hb h0 ht
  rw [(kinematics θ).q0,sub_zero,sub_zero,one_mul,Real.norm_of_nonneg ht.1] at h
  exact h.trans ht.2

theorem path_lipschitz (hθ : θ ∈ Window) (hs : s ∈ Window) (ht : t ∈ Window) (p : Vec) :
    dist (flow (offset θ) s p) (flow (offset θ) t p) ≤ 2 * dist s t := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => flow (offset θ) u p)
    (f' := fun u => field (impulse θ) u (flow (offset θ) u p))
    (fun u hu => (flow_rate (kinematics θ) hu p).hasDerivWithinAt) _ ht hs
  intro u hu
  change ‖field (impulse θ) u (flow (offset θ) u p)‖ ≤ 2
  rw [along]
  apply (norm_add_le _ _).trans
  have h : ‖shearVec p‖ ≤ 1 := by
    rw [shearVec,norm_smul,unit_transverse,mul_one,Real.norm_eq_abs,abs_le]
    have ha : -1 ≤ clip (p 2) := le_min (by norm_num) (le_max_left _ _)
    have hb : clip (p 2) ≤ 1 := min_le_left _ _
    constructor <;> linarith only [ha,hb]
  rw [norm_smul,unit_axis,mul_one]
  linarith only [h,impulse_bound hθ hu]

theorem tagged_distance (hθ : θ ∈ Window) (hs : s ∈ Window) (ht : t ∈ Window) (U : Set Vec) :
    hausdorffDist (insert (tip θ s • axis) (flow (offset θ) s '' U))
      (insert (tip θ t • axis) (flow (offset θ) t '' U)) ≤ 2 * dist s t := by
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ (rfl | ⟨p,hp,rfl⟩)
    · exact ⟨_,mem_insert _ _,tip_lipschitz hθ hs ht⟩
    · exact ⟨_,subset_insert _ _ (mem_image_of_mem _ hp),path_lipschitz hθ hs ht p⟩
  · rintro _ (rfl | ⟨p,hp,rfl⟩)
    · exact ⟨_,mem_insert _ _,(dist_comm _ _).le.trans (tip_lipschitz hθ hs ht)⟩
    · exact ⟨_,subset_insert _ _ (mem_image_of_mem _ hp),
        (dist_comm _ _).le.trans (path_lipschitz hθ hs ht p)⟩

theorem front (hθ : θ ∈ Window) (ht : t ∈ Window) :
    frontier (region θ t) = insert (tip θ t • axis) (flow (offset θ) t '' frontier box) := by
  let U := flow (offset θ) t '' box
  have h : interior (region θ t) = interior U :=
    Subset.antisymm (interior_maximal (subset_closure.trans (visible hθ ht).le) isOpen_interior)
      (interior_mono (subset_insert _ _))
  have hc : IsClosed U := (box_data.1.image (flow (offset θ) t).continuous).isClosed
  rw [Homeomorph.image_frontier]
  have ha := (touches hθ ht).2
  rw [frontier,frontier,(compact θ t).isClosed.closure_eq,h,hc.closure_eq]
  rw [h] at ha
  ext x
  change (x = tip θ t • axis ∨ x ∈ U) ∧ x ∉ interior U ↔
    x = tip θ t • axis ∨ x ∈ U ∧ x ∉ interior U
  constructor
  · rintro ⟨rfl | hx, hn⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx,hn⟩
  · rintro (rfl | ⟨hx,hn⟩)
    · exact ⟨Or.inl rfl,ha⟩
    · exact ⟨Or.inr hx,hn⟩

/-- Hausdorff continuity of both the region and its frontier still allows
all the members of the family. -/
theorem time_regular (hθ : θ ∈ Window) (hs : s ∈ Window) (ht : t ∈ Window) :
    hausdorffDist (region θ s) (region θ t) ≤ 2 * dist s t ∧
    hausdorffDist (frontier (region θ s)) (frontier (region θ t)) ≤ 2 * dist s t := by
  rw [front hθ hs,front hθ ht]
  exact ⟨tagged_distance hθ hs ht box,tagged_distance hθ hs ht (frontier box)⟩

end Regularity

section Selection

theorem box_supported : Supported box where
  touches := by
    have h := touches (θ := 0) (t := 0) ⟨le_rfl,zero_le_one⟩ ⟨le_rfl,zero_le_one⟩
    simpa only [(same_initial 0).1,show tip 0 0 = 0 by simp [tip],zero_smul] using h
  behind p hp := box_data.2.2.2.2 p (box_data.1.isClosed.frontier_subset hp)

theorem box_carrier : carrier box = box :=
  regular_carrier box_data.1.isClosed box_data.2.2.1.ge

theorem measured_region {θ t : ℝ} (ht : t ∈ Window) :
    carrier (region θ t) = flow (offset θ) t '' box := by
  rw [region,carrier_congr (insert_ae_eq_self _ _),
    carrier_motion box_data.1 (kinematics θ) ht,box_carrier]

theorem excluded {θ : ℝ} (hθ : θ ∈ Window) :
    ¬ Resolved box (region θ) (field (impulse θ)) := by
  have h1 : (1:ℝ) ∈ Window := ⟨zero_le_one,le_rfl⟩
  have hn : (carrier box).Nonempty := box_carrier.symm ▸ ⟨0,box_data.2.2.2.1⟩
  intro hw
  have h := (force_test hn (family hθ)).mp hw h1
  have hu : axis ∉ flow (offset θ) 1 '' box := by
    rw [← visible hθ h1]
    exact (isolated_tip hθ).2
  have hf : (frontier (flow (offset θ) 1 '' box)).Nonempty := by
    rw [← Homeomorph.image_frontier]
    exact ⟨_,mem_image_of_mem _ box_supported.touches⟩
  have hpos : 0 < infDist axis (frontier (flow (offset θ) 1 '' box)) :=
    (isClosed_frontier.not_mem_iff_infDist_pos hf).mp
      (fun hx => hu ((box_data.1.image (flow (offset θ) 1).continuous).isClosed.frontier_subset hx))
  rw [load_formula hθ h1,show tip θ 1 = 1 by unfold tip; ring,sub_self] at h
  simp only [supportLoad,loadAt,measured_region h1] at h
  exact hpos.ne h

end Selection

end Ghost

section Applications

open Metric
variable {S P : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}
  {t ρ R : ℝ} {a q : ℝ → ℝ} {y : ℝ → ℝ × ℝ}

theorem finite_cloud (hk : IsCompact S) (hr : 0 < ρ) :
    ∃ P : Set Vec, P.Finite ∧ Cover (frontier (carrier S)) P ρ := by
  have hf := (carrier_compact hk).of_isClosed_subset isClosed_frontier
    (carrier_closed S).frontier_subset
  obtain ⟨P,hp,hn,hc⟩ := hf.finite_cover_balls hr
  refine ⟨P,hn,hr.le,fun x hx => ?_,fun z hz => ⟨z,hp hz,(dist_self z).le.trans hr.le⟩⟩
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hc hx)
  obtain ⟨hm,hd⟩ := mem_iUnion.mp hz
  exact ⟨z,hm,(mem_ball.mp hd).le⟩

/-- With only a point cloud available, the boundary estimate pays the coverage
cost a second time when the frontier itself is reconstructed. -/
theorem cloud_front (hr : Represents S W v a q)
    (h : Cover (frontier (carrier S)) P ρ) (ht : t ∈ Window)
    (he : Estimate (carrier S) W v a y P t R ρ) :
    hausdorffDist (frontier (carrier (W t)))
      (flow (fun s => (y s).1) t '' P) ≤ R + 3/2*ρ := by
  let Y := flow (fun s => (y s).1) t
  have hg (p z : Vec) (hd : dist p z ≤ ρ) : dist (flow a t p) (Y z) ≤ R + 3/2*ρ := by
    have hu : dist (Y p) (Y z) ≤ 3/2*dist p z := by
      have hl := flow_space ht (y t) p z
      have hy : ⇑(place (encode t (y t))) = Y :=
        placement (fun s => (y s).1) (fun s => (y s).2) t
      rwa [hy] at hl
    exact (dist_triangle _ (Y p) _).trans (add_le_add (he.1 p)
      (hu.trans (mul_le_mul_of_nonneg_left hd (by norm_num))))
  rw [(hr t ht).1,← Homeomorph.image_frontier]
  apply hausdorffDist_le_of_mem_dist (add_nonneg (dist_nonneg.trans (he.1 0))
    (mul_nonneg (by norm_num) h.nonneg))
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨z,hz,hd⟩ := h.left p hp
    exact ⟨Y z,⟨z,hz,rfl⟩,hg p z hd⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,hp,hd⟩ := h.right z hz
    rw [dist_comm] at hd
    exact ⟨_,⟨p,hp,rfl⟩,(dist_comm _ _).le.trans (hg p z hd)⟩

def inverseLabel (t : ℝ) (x : Vec) := x - polyShift t • axis - t • shearVec x

theorem inverse_exact (a : ℝ → ℝ) (t : ℝ) (x : Vec) :
    (flow a t).symm x = x - a t • axis - t • shearVec x := by
  change x - a t • axis - t • shearVec (x - a t • axis) = _
  simp +decide [shearVec,axis,Pi.single_apply]

theorem inverse_error
    (he : Estimate (carrier S) W v a polyState (frontier (carrier S)) t R 0)
    (x : Vec) : dist ((flow a t).symm x) (inverseLabel t x) ≤ R := by
  have hh := he.1 0
  change dist ((0:Vec) + t • shearVec 0 + a t • axis)
    ((0:Vec) + t • shearVec 0 + polyShift t • axis) ≤ _ at hh
  rw [dist_add_left] at hh
  rw [inverse_exact,inverseLabel,dist_sub_right,dist_sub_left]
  exact hh

/-- Classification by the inverse label for the explicit box.
The uncertain strip is deliberately left unclassified. -/
theorem query (hw : Resolved Ghost.box W v) (ht : t ∈ Window) (x : Vec) :
    let R : ℝ := 1/23000000
    let r := dist (inverseLabel t x) (-axis)
    (r + R ≤ 1 → x ∈ carrier (W t)) ∧
    (1 + R < r → x ∉ carrier (W t)) ∧
    (x ∈ carrier (W t) → dist (v t x) (field polySpeed t x) ≤ R) ∧
    dist (supportLoad W t) (1 - polyShift t) ≤ R := by
  intro R r
  have hh : Supported (carrier Ghost.box) := by rw [Ghost.box_carrier]; exact Ghost.box_supported
  obtain ⟨a,q,hr,hp⟩ := polynomial_certificate hw hh
  have he := hp t ht
  have hi := inverse_error he x
  have hm : x ∈ carrier (W t) ↔ dist ((flow a t).symm x) (-axis) ≤ 1 := by
    rw [(hr t ht).1,Ghost.box_carrier]
    constructor
    · rintro ⟨p,hp',hx⟩
      rw [← hx,Homeomorph.symm_apply_apply]
      exact hp'
    · exact fun h => ⟨_,h,(flow a t).apply_symm_apply _⟩
  refine ⟨fun h => hm.mpr ?_,fun h hx => ?_,he.2.1 x,?_⟩
  · exact (dist_triangle _ (inverseLabel t x) _).trans
      ((add_le_add hi (le_refl _)).trans ((add_comm R r).le.trans h))
  · exact (not_le_of_gt h) ((dist_triangle _ ((flow a t).symm x) _).trans
      ((add_le_add ((dist_comm _ _).le.trans hi) (hm.mp hx)).trans (add_comm R 1).le))
  · have h := he.2.2.1
    change dist _ (drive (carrier Ghost.box) t (polyState t)).2 ≤ _ at h
    rw [poly_clearance hh ht,mul_zero,add_zero] at h
    exact h

end Applications

end Kasumi.Evolve.Feedback.Kinetic
end

#print axioms Kasumi.Evolve.Feedback.Kinetic.along
#print axioms Kasumi.Evolve.Feedback.Kinetic.flow_zero
#print axioms Kasumi.Evolve.Feedback.Kinetic.field_zero
#print axioms Kasumi.Evolve.Feedback.Kinetic.flow_rate
#print axioms Kasumi.Evolve.Feedback.Kinetic.follow_cont
#print axioms Kasumi.Evolve.Feedback.Kinetic.follow_change
#print axioms Kasumi.Evolve.Feedback.Kinetic.forward
#print axioms Kasumi.Evolve.Feedback.Kinetic.carrier_closed
#print axioms Kasumi.Evolve.Feedback.Kinetic.carrier_minimal
#print axioms Kasumi.Evolve.Feedback.Kinetic.carrier_inside
#print axioms Kasumi.Evolve.Feedback.Kinetic.carrier_compact
#print axioms Kasumi.Evolve.Feedback.Kinetic.carrier_ae
#print axioms Kasumi.Evolve.Feedback.Kinetic.carrier_congr
#print axioms Kasumi.Evolve.Feedback.Kinetic.carrier_id
#print axioms Kasumi.Evolve.Feedback.Kinetic.regular_carrier
#print axioms Kasumi.Evolve.Feedback.Kinetic.observed_subset
#print axioms Kasumi.Evolve.Feedback.Kinetic.same_image
#print axioms Kasumi.Evolve.Feedback.Kinetic.recover
#print axioms Kasumi.Evolve.Feedback.Kinetic.launch
#print axioms Kasumi.Evolve.Feedback.Kinetic.adjoint
#print axioms Kasumi.Evolve.Feedback.Kinetic.adjoint_flux
#print axioms Kasumi.Evolve.Feedback.Kinetic.invariant
#print axioms Kasumi.Evolve.Feedback.Kinetic.measured_graph
#print axioms Kasumi.Evolve.Feedback.Kinetic.particle
#print axioms Kasumi.Evolve.Feedback.Kinetic.identify
#print axioms Kasumi.Evolve.Feedback.Kinetic.antiderivative
#print axioms Kasumi.Evolve.Feedback.Kinetic.primitives
#print axioms Kasumi.Evolve.Feedback.Kinetic.placement
#print axioms Kasumi.Evolve.Feedback.Kinetic.response
#print axioms Kasumi.Evolve.Feedback.Kinetic.encode_lip
#print axioms Kasumi.Evolve.Feedback.Kinetic.drive_lip
#print axioms Kasumi.Evolve.Feedback.Kinetic.drive_cont
#print axioms Kasumi.Evolve.Feedback.Kinetic.reduced_track
#print axioms Kasumi.Evolve.Feedback.Kinetic.equal_primitive
#print axioms Kasumi.Evolve.Feedback.Kinetic.reduced_exists
#print axioms Kasumi.Evolve.Feedback.Kinetic.load_cont
#print axioms Kasumi.Evolve.Feedback.Kinetic.transport_integral
#print axioms Kasumi.Evolve.Feedback.Kinetic.classify
#print axioms Kasumi.Evolve.Feedback.Kinetic.evolving
#print axioms Kasumi.Evolve.Feedback.Kinetic.carrier_motion
#print axioms Kasumi.Evolve.Feedback.Kinetic.change_load
#print axioms Kasumi.Evolve.Feedback.Kinetic.resolved_solution
#print axioms Kasumi.Evolve.Feedback.Kinetic.resolved_reduction
#print axioms Kasumi.Evolve.Feedback.Kinetic.reduced_unique
#print axioms Kasumi.Evolve.Feedback.Kinetic.rigid
#print axioms Kasumi.Evolve.Feedback.Kinetic.resolved_unique
#print axioms Kasumi.Evolve.Feedback.Kinetic.all_compact
#print axioms Kasumi.Evolve.Feedback.Kinetic.material_resolved
#print axioms Kasumi.Evolve.Feedback.Kinetic.material_unique
#print axioms Kasumi.Evolve.Feedback.Kinetic.material_iff
#print axioms Kasumi.Evolve.Feedback.Kinetic.observed_force
#print axioms Kasumi.Evolve.Feedback.Kinetic.force_test
#print axioms Kasumi.Evolve.Feedback.Kinetic.material_ode
#print axioms Kasumi.Evolve.Feedback.Kinetic.material_equations
#print axioms Kasumi.Evolve.Feedback.Kinetic.flow_space
#print axioms Kasumi.Evolve.Feedback.Kinetic.probe_cover
#print axioms Kasumi.Evolve.Feedback.Kinetic.scan_bound
#print axioms Kasumi.Evolve.Feedback.Kinetic.state_error
#print axioms Kasumi.Evolve.Feedback.Kinetic.estimate
#print axioms Kasumi.Evolve.Feedback.Kinetic.field_certificate
#print axioms Kasumi.Evolve.Feedback.Kinetic.poly_derivative
#print axioms Kasumi.Evolve.Feedback.Kinetic.poly_clearance
#print axioms Kasumi.Evolve.Feedback.Kinetic.poly_residual
#print axioms Kasumi.Evolve.Feedback.Kinetic.poly_bound
#print axioms Kasumi.Evolve.Feedback.Kinetic.polynomial_certificate
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.box_data
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.kinematics
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.bounds
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.behind
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.compact
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.touches
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.load_formula
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.same_initial
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.invisible
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.family
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.fluid_neighborhood
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.common_volume
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.terminal_gap
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.obstruction
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.visible
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.bulk_coordinate
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.isolated_tip
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.shape_gap
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.sharp
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.tip_lipschitz
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.impulse_bound
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.path_lipschitz
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.tagged_distance
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.front
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.time_regular
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.box_supported
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.box_carrier
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.measured_region
#print axioms Kasumi.Evolve.Feedback.Kinetic.Ghost.excluded
#print axioms Kasumi.Evolve.Feedback.Kinetic.finite_cloud
#print axioms Kasumi.Evolve.Feedback.Kinetic.cloud_front
#print axioms Kasumi.Evolve.Feedback.Kinetic.inverse_exact
#print axioms Kasumi.Evolve.Feedback.Kinetic.inverse_error
#print axioms Kasumi.Evolve.Feedback.Kinetic.query
