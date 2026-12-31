import kinetic

/-! WP 45. Dissipative pressureless flow with a clipped initial shear.
Mass, momentum and a kinetic energy inequality determine the occupied
support and the velocity almost everywhere. Each of finitely many
interacting phases may have an arbitrary compact initial region of
positive volume. The axial forcing is spatially uniform within a phase. -/
noncomputable section
namespace Kasumi.Evolve.Feedback.Euler
open Coupled EvolveMotion TestBody Transport MeasureTheory Set Equations Kinetic
open scoped Topology NNReal BoundedContinuousFunction


section BalanceLaws

/-- The material derivative of a scalar test in time and position. -/
def rateAlong (v : ℝ → Vec → Vec) (φ : ℝ × Vec → ℝ) (t : ℝ) (x : Vec) :=
  fderiv ℝ φ (t,x) (1,v t x)

def Mass (S : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec) : Prop :=
  ∀ s ∈ Window, ∀ φ : ℝ × Vec → ℝ, ContDiff ℝ 1 φ →
    IntegrableOn (fun t => ∫ x in W t, rateAlong v φ t x) (Ioc 0 s) ∧
    (∫ t in Ioc 0 s, ∫ x in W t, rateAlong v φ t x) =
      (∫ x in W s, φ (s,x)) - ∫ p in S, φ (0,p)

def Momentum (S : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec) (b : ℝ → ℝ) :=
  ∀ j : Axis, ∀ s ∈ Window, ∀ φ : ℝ × Vec → ℝ, ContDiff ℝ 1 φ →
    let r := fun t x => rateAlong v φ t x * v t x j + φ (t,x) * (b t • axis) j
    IntegrableOn (fun t => ∫ x in W t, r t x) (Ioc 0 s) ∧
    (∫ t in Ioc 0 s, ∫ x in W t, r t x) =
      (∫ x in W s, φ (s,x) * v s x j) - ∫ p in S, φ (0,p) * shearVec p j

def Energy (S : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec) (b : ℝ → ℝ) :=
  ∀ s ∈ Window,
    IntegrableOn (fun t => ∫ x in W t, b t * v t x 0) (Ioc 0 s) ∧
    (∫ x in W s, kinetic (v s x)) - (∫ p in S, kinetic (shearVec p)) ≤
      ∫ t in Ioc 0 s, ∫ x in W t, b t * v t x 0

structure Dissipative (S : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec)
    (b : ℝ → ℝ) : Prop where
  compact : ∀ t ∈ Window, IsCompact (W t)
  velocity : ∀ t ∈ Window, ContinuousOn (v t) (W t)
  initial : W 0 = S
  force : ContinuousOn b Window
  mass : Mass S W v
  momentum : Momentum S W v b
  energy : Energy S W v b

def layer (z : ℝ) := clip z / 2

structure SmoothLayer (h : ℝ → ℝ) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ 1 h
  slope : ∀ z, |deriv h z| ≤ 1/2
  close : ∀ z, |h z - layer z| ≤ ε

end BalanceLaws

section KineticTests

variable {S : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec} {b : ℝ → ℝ}
  {φ : ℝ × Vec → ℝ} {m : Vec → ℝ} {s : ℝ}

/-- A product of a space-time test and an arbitrary velocity moment. -/
def momentTest (φ : ℝ × Vec → ℝ) (m : Vec → ℝ) (y : ℝ × Phase) :=
  φ (y.1,y.2.1) * m y.2.2

theorem momentTest_smooth (hφ : ContDiff ℝ 1 φ) (hm : ContDiff ℝ 1 m) :
    ContDiff ℝ 1 (momentTest φ m) :=
  (hφ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
    (hm.comp (contDiff_snd.comp contDiff_snd))

theorem momentTest_flux (hφ : ContDiff ℝ 1 φ) (hm : ContDiff ℝ 1 m) (t : ℝ) (x : Vec) :
    flux b v (momentTest φ m) t x =
      rateAlong v φ t x * m (v t x) + φ (t,x) * fderiv ℝ m (v t x) (b t • axis) := by
  have h := ((momentTest_smooth hφ hm).differentiable le_rfl
    (t,x,v t x)).hasFDerivAt.hasLineDerivAt (1,v t x,b t • axis)
  have hx := (hφ.differentiable le_rfl (t,x)).hasFDerivAt.hasLineDerivAt (1,v t x)
  have hu := (hm.differentiable le_rfl (v t x)).hasFDerivAt.hasLineDerivAt (b t • axis)
  unfold HasLineDerivAt at hx hu
  have hp := hx.mul hu
  simp only [zero_smul,add_zero] at hp
  exact HasDerivAt.unique h hp

theorem moment_identity (hw : Evolution S W v b) (hs : s ∈ Window)
    (hφ : ContDiff ℝ 1 φ) (hm : ContDiff ℝ 1 m) :
    let r := fun t x => rateAlong v φ t x * m (v t x) +
      φ (t,x) * fderiv ℝ m (v t x) (b t • axis)
    IntegrableOn (fun t => ∫ x in W t, r t x) (Ioc 0 s) ∧
    (∫ t in Ioc 0 s, ∫ x in W t, r t x) =
      (∫ x in W s, φ (s,x) * m (v s x)) - ∫ p in S, φ (0,p) * m (shearVec p) := by
  have h := hw.law s hs _ (momentTest_smooth hφ hm)
  simp only [momentTest_flux hφ hm] at h
  exact h

theorem mass_of_kinetic (hw : Evolution S W v b) : Mass S W v := by
  intro s hs φ hφ
  simpa only [fderiv_const_apply,ContinuousLinearMap.zero_apply,mul_zero,add_zero,mul_one] using
    moment_identity hw hs hφ (m := fun _ => 1) contDiff_const

theorem momentum_of_kinetic (hw : Evolution S W v b) : Momentum S W v b := by
  intro j s hs φ hφ
  have he (u w : Vec) : fderiv ℝ (fun z : Vec => z j) u w = w j := by
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j u).fderiv]
    rfl
  simpa only [he] using moment_identity hw hs hφ (contDiff_apply ℝ ℝ j)

/-- The kinetic graph equation gives the local work identity, including both traces. -/
theorem local_energy (hw : Evolution S W v b) (hs : s ∈ Window) (hφ : ContDiff ℝ 1 φ) :
    let r := fun t x => rateAlong v φ t x * kinetic (v t x) + φ (t,x) * (b t * v t x 0)
    IntegrableOn (fun t => ∫ x in W t, r t x) (Ioc 0 s) ∧
    (∫ t in Ioc 0 s, ∫ x in W t, r t x) =
      (∫ x in W s, φ (s,x) * kinetic (v s x)) - ∫ p in S, φ (0,p) * kinetic (shearVec p) := by
  have he (u : Vec) (c : ℝ) : fderiv ℝ Equations.kinetic u (c • axis) = c * u 0 := by
    rw [kinetic_work,Fin.sum_univ_three]
    simp +decide [axis,Pi.single_apply,mul_comm]
  simpa only [he] using moment_identity hw hs hφ kinetic_c1

theorem global_energy (hw : Evolution S W v b) (hs : s ∈ Window) :
    IntegrableOn (fun t => ∫ x in W t, b t * v t x 0) (Ioc 0 s) ∧
    (∫ x in W s, kinetic (v s x)) - (∫ p in S, kinetic (shearVec p)) =
      ∫ t in Ioc 0 s, ∫ x in W t, b t * v t x 0 := by
  have h := local_energy hw hs (φ := fun _ => 1) contDiff_const
  simp only [rateAlong,fderiv_const_apply,ContinuousLinearMap.zero_apply,zero_mul,one_mul,
    zero_add] at h
  exact ⟨h.1,h.2.symm⟩

theorem euler_of_kinetic (hw : Evolution S W v b) : Dissipative S W v b := by
  refine ⟨hw.compact,hw.velocity,hw.initial,hw.force,mass_of_kinetic hw,
    momentum_of_kinetic hw,fun s hs => ?_⟩
  have h := global_energy hw hs
  exact ⟨h.1,h.2.le⟩

end KineticTests

section Regularization

/-- Smooth the two translated absolute values in the clipped shear.
The derivative bound is independent of the regularization scale. -/
theorem smooth_layer {ε : ℝ} (he : 0 < ε) : ∃ h, SmoothLayer h ε := by
  let f := fun z : ℝ => Real.sqrt (z^2 + ε^2)
  let d := fun z : ℝ => (2*z) / (2 * f z)
  have hx (z : ℝ) : 0 < z^2 + ε^2 := by positivity
  have hc : ContDiff ℝ 1 f :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt (fun z => (hx z).ne')
  have hd (z : ℝ) : HasDerivAt f (d z) z := by
    simpa only [Nat.cast_ofNat,show 2-1 = (1:ℕ) by rfl,pow_one] using
      (((hasDerivAt_pow 2 z).add_const (ε^2)).sqrt (hx z).ne')
  have lo (z : ℝ) : |z| ≤ f z := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hi (z : ℝ) : f z ≤ |z| + ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [sq_abs z,mul_nonneg (abs_nonneg z) he.le]
  have bound (z : ℝ) : |d z| ≤ 1 := by
    have hp : 0 < 2 * f z := mul_pos (by norm_num) (Real.sqrt_pos.mpr (hx z))
    rw [show d z = (2*z)/(2*f z) from rfl,abs_div,abs_of_pos hp,div_le_iff₀ hp,
      one_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (lo z) (by norm_num)
  refine ⟨fun z => (f (z+1) - f (z-1))/4,?_,?_,?_⟩
  · exact ((hc.comp (contDiff_id.add contDiff_const)).sub
      (hc.comp (contDiff_id.sub contDiff_const))).div_const 4
  · intro z
    have h1 := (hd (z+1)).comp z ((hasDerivAt_id' z).add_const 1)
    have h2 := (hd (z-1)).comp z ((hasDerivAt_id' z).sub_const 1)
    have hr : HasDerivAt (fun u => (f (u+1)-f (u-1))/4)
        ((d (z+1)-d (z-1))/4) z := by
      simpa only [mul_one] using (h1.sub h2).div_const 4
    rw [hr.deriv,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [abs_sub (d (z+1)) (d (z-1)),bound (z+1),bound (z-1)]
  · intro z
    have hclip : layer z = (|z+1| - |z-1|)/4 := by
      unfold layer clip
      rcases le_total z (-1) with hz | hz
      · rw [max_eq_left hz,min_eq_right (by norm_num),abs_of_nonpos (by linarith : z+1 ≤ 0),
          abs_of_nonpos (by linarith : z-1 ≤ 0)]
        ring
      rw [max_eq_right hz,abs_of_nonneg (by linarith : 0 ≤ z+1)]
      rcases le_total z 1 with hl | hl
      · rw [min_eq_right hl,abs_of_nonpos (by linarith : z-1 ≤ 0)]
        ring
      · rw [min_eq_left hl,abs_of_nonneg (by linarith : 0 ≤ z-1)]
        ring
    rw [hclip,abs_le]
    constructor <;> linarith only [lo (z+1),lo (z-1),hi (z+1),hi (z-1),he]

end Regularization

section MassTransport

variable {S U V : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}
  {a q b h : ℝ → ℝ} {T : Set ℝ} {ψ : Vec → ℝ} {s t : ℝ}

/-- A single smooth formula for the shear is sufficient on an open slab.
The test vanishes outside that slab, including on the cut planes. -/
def SlabTests (U V : Set Vec) : Prop :=
  ∀ T : Set ℝ, IsOpen T → ∀ h : ℝ → ℝ, ContDiff ℝ 1 h → EqOn h layer T →
    ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → (∀ x, x 2 ∉ T → ψ x = 0) →
      (∫ x in U, ψ x) = ∫ x in V, ψ x

theorem layer_chart {z : ℝ} (h₁ : z ≠ -1) (h₂ : z ≠ 1) :
    ∃ T : Set ℝ, IsOpen T ∧ z ∈ T ∧ ∃ h : ℝ → ℝ, ContDiff ℝ 1 h ∧ EqOn h layer T := by
  rcases lt_or_gt_of_ne h₁ with hz | hz
  · refine ⟨Iio (-1),isOpen_Iio,hz,fun _ => -1/2,contDiff_const,?_⟩
    intro y hy
    rw [layer,clip,max_eq_left (le_of_lt hy),min_eq_right (by norm_num)]
  rcases lt_or_gt_of_ne h₂ with hw | hw
  · refine ⟨Ioo (-1) 1,isOpen_Ioo,⟨hz,hw⟩,fun y => y/2,contDiff_id.div_const 2,?_⟩
    intro y hy
    rw [layer,clip,max_eq_right hy.1.le,min_eq_right hy.2.le]
  · refine ⟨Ioi 1,isOpen_Ioi,hw,fun _ => 1/2,contDiff_const,?_⟩
    intro y hy
    rw [layer,clip,min_eq_left ((le_of_lt hy).trans (le_max_right _ _))]

theorem slab_inclusion (hu : IsCompact U) (hv : IsCompact V)
    (hm : SlabTests U V) : carrier U ⊆ carrier V := by
  have away (c : ℝ) : ∀ᵐ x : Vec ∂volume, x 2 ≠ c :=
    Measure.ae_eval_ne (α := fun _ : Axis => ℝ) (fun _ => volume) 2 c
  have ha : ∀ᵐ x ∂volume.restrict U, x ∈ carrier U := by
    rw [Measure.restrict_congr_set (carrier_ae hu.isClosed).symm]
    exact ae_restrict_mem (carrier_closed _).measurableSet
  apply carrier_minimal (carrier_closed _)
  filter_upwards [ha,ae_restrict_of_ae (away (-1)),ae_restrict_of_ae (away 1)]
    with x hx h₁ h₂
  obtain ⟨T,ho,hx',h,hd,he⟩ := layer_chart h₁ h₂
  have hopen : IsOpen {y : Vec | y 2 ∈ T ∧ y ∉ carrier V} :=
    (ho.preimage (continuous_apply 2)).inter (carrier_closed V).isOpen_compl
  obtain ⟨ψ,hs,hψ,hr⟩ := hopen.exists_smooth_support_eq
  have test (y : Vec) : ψ y ≠ 0 ↔ y 2 ∈ T ∧ y ∉ carrier V := by
    rw [← Function.mem_support,hs]
    rfl
  have hz : (∫ y in U, ψ y) = 0 := by
    rw [hm T ho h hd he ψ (hψ.of_le (by norm_num))
      (fun y hy => by_contra fun hh => hy ((test y).mp hh).1),
      setIntegral_congr_set (carrier_ae hv.isClosed).symm]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy =>
      by_contra fun hh => ((test y).mp hh).2 hy
  have hn : 0 ≤ ψ := fun y => (hr (mem_range_self y)).1
  have hh := (integral_eq_zero_iff_of_nonneg hn
    (hψ.continuous.continuousOn.integrableOn_compact hu)).mp hz
  have hzero : IsClosed {y | ψ y = 0} := isClosed_eq hψ.continuous continuous_const
  exact by_contra fun hnot => (test x).mpr ⟨hx',hnot⟩ (carrier_minimal hzero hh hx)

def slabTest (a h : ℝ → ℝ) (s : ℝ) (ψ : Vec → ℝ) (u : ℝ × Vec) :=
  ψ (u.2 + (s-u.1) • (h (u.2 2) • transverse) + (a s-a u.1) • axis)

theorem slab_smooth (hp : Primitive b a q) (hh : ContDiff ℝ 1 h)
    (hψ : ContDiff ℝ 1 ψ) (s : ℝ) : ContDiff ℝ 1 (slabTest a h s ψ) := by
  have hc : ContDiff ℝ 1 (fun u : ℝ × Vec => h (u.2 2)) :=
    hh.comp ((contDiff_apply ℝ ℝ (2:Axis)).comp contDiff_snd)
  exact hψ.comp ((contDiff_snd.add
    ((contDiff_const.sub contDiff_fst).smul (hc.smul contDiff_const))).add
      ((contDiff_const.sub (hp.ca.comp contDiff_fst)).smul contDiff_const))

theorem slab_constant (he : EqOn h layer T)
    (hz : ∀ x : Vec, x 2 ∉ T → ψ x = 0) (a : ℝ → ℝ) (s t : ℝ) (p : Vec) :
    slabTest a h s ψ (t,flow a t p) = ψ (flow a s p) := by
  have third (r : ℝ) : flow a r p 2 = p 2 := by
    change (p + r • shearVec p + a r • axis) 2 = _
    simp +decide [shearVec,axis,transverse,Pi.single_apply]
  unfold slabTest
  by_cases ht : p 2 ∈ T
  · simp only [third,he ht]
    congr 1
    change p + t • shearVec p + a t • axis + (s-t) • shearVec p +
      (a s-a t) • axis = p + s • shearVec p + a s • axis
    rw [sub_smul,sub_smul]
    abel
  · rw [hz _ (by simp +decide [third,transverse,axis,Pi.single_apply,ht]),
      hz _ (by rwa [third])]

theorem slab_rate (hp : Primitive b a q) (hh : ContDiff ℝ 1 h)
    (he : EqOn h layer T) (hψ : ContDiff ℝ 1 ψ) (hz : ∀ x : Vec, x 2 ∉ T → ψ x = 0)
    (s : ℝ) (ht : t ∈ Window) (x : Vec) :
    rateAlong (field q) (slabTest a h s ψ) t x = 0 := by
  obtain ⟨p,rfl⟩ := (flow a t).surjective x
  have hd := ((slab_smooth hp hh hψ s).differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (flow_rate hp ht p))
  have hc : slabTest a h s ψ ∘ (fun r => (r,flow a r p)) = fun _ => ψ (flow a s p) :=
    funext fun r => slab_constant he hz a s r p
  rw [hc] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem transported_slab (hk : IsCompact S) (hc : ∀ t ∈ Window, IsCompact (W t))
    (hm : Mass S W v) (hp : Primitive b a q)
    (hv : ∀ t ∈ Window, EqOn (v t) (field q t) (carrier (W t))) (s : ℝ) (hs : s ∈ Window) :
    SlabTests (W s) (flow a s '' S) := by
  intro T _ h hh he ψ hψ hz
  have hw := (hm s hs _ (slab_smooth hp hh hψ s)).2
  have hd (t : ℝ) (ht : t ∈ Ioc (0:ℝ) s) :
      (∫ x in W t, rateAlong v (slabTest a h s ψ) t x) = 0 := by
    have ht' : t ∈ Window := ⟨ht.1.le,ht.2.trans hs.2⟩
    rw [setIntegral_congr_set (carrier_ae (hc t ht').isClosed).symm]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    unfold rateAlong
    rw [hv t ht' hx]
    exact slab_rate hp hh he hψ hz s ht' x
  have hi (p : Vec) : slabTest a h s ψ (0,p) = ψ (flow a s p) := by
    simpa only [flow_zero hp] using slab_constant he hz a s 0 p
  have hf (x : Vec) : slabTest a h s ψ (s,x) = ψ x := by simp [slabTest]
  rw [setIntegral_eq_zero_of_forall_eq_zero hd] at hw
  simp only [hi,hf] at hw
  exact (sub_eq_zero.mp hw.symm).trans
    (warp_integral hk.measurableSet s (a s • axis) ψ).symm

theorem transport_support (hk : IsCompact S) (hc : ∀ t ∈ Window, IsCompact (W t))
    (hm : Mass S W v) (hp : Primitive b a q)
    (hv : ∀ t ∈ Window, EqOn (v t) (field q t) (carrier (W t))) (s : ℝ) (hs : s ∈ Window) :
    carrier (W s) = flow a s '' carrier S := by
  have hh := transported_slab hk hc hm hp hv s hs
  have hf := hk.image (flow a s).continuous
  rw [← carrier_motion hk hp hs]
  exact Subset.antisymm (slab_inclusion (hc s hs) hf hh)
    (slab_inclusion hf (hc s hs) (fun T ho h hd he ψ hψ hz => (hh T ho h hd he ψ hψ hz).symm))

end MassTransport

section MomentBounds

/-- Spatial moments are required on every time slice, including the traces. -/
structure Moments (U : Set Vec) (u : Vec → Vec) (T : Vec → Axis → Vec) (d : Vec → ℝ) : Prop where
  compact : IsCompact U
  first : ∀ j, IntegrableOn (fun x => u x j) U
  second : ∀ i j, IntegrableOn (fun x => u x i * u x j) U
  stress : ∀ i j, IntegrableOn (fun x => T x i j) U
  defect : IntegrableOn d U
  bound : ∀ᵐ x ∂volume.restrict U,
    0 ≤ d x ∧ |T x 1 2| ≤ d x ∧ ∀ i j, |T x i j| ≤ 2 * d x

def momRate (v : ℝ → Vec → Vec) (b : ℝ → ℝ) (T : ℝ → Vec → Axis → Vec)
    (j : Axis) (φ : ℝ × Vec → ℝ) (t : ℝ) (x : Vec) :=
  rateAlong v φ t x * v t x j + φ (t,x) * (b t • axis) j +
    fderiv ℝ φ (t,x) (0,T t x j)

/-- The energy allowance η is cumulative from the initial slice.
No continuity of the velocity on a slice, and no equality of energy, are assumed. -/
structure Relaxed (S : Set Vec) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec)
    (b : ℝ → ℝ) (T : ℝ → Vec → Axis → Vec) (d : ℝ → Vec → ℝ) (η : ℝ) : Prop where
  initial : W 0 = S
  slices : ∀ t ∈ Window, Moments (W t) (v t) (T t) (d t)
  force : ContinuousOn b Window
  mass : Mass S W v
  momentum : ∀ j : Axis, ∀ s ∈ Window, ∀ φ : ℝ × Vec → ℝ, ContDiff ℝ 1 φ →
    IntegrableOn (fun t => ∫ x in W t, momRate v b T j φ t x) (Ioc 0 s) ∧
    (∫ t in Ioc 0 s, ∫ x in W t, momRate v b T j φ t x) =
      (∫ x in W s, φ (s,x) * v s x j) - ∫ p in S, φ (0,p) * shearVec p j
  energy : ∀ s ∈ Window,
    IntegrableOn (fun t => ∫ x in W t, b t * v t x 0) (Ioc 0 s) ∧
    (∫ x in W s, kinetic (v s x) + d s x) - (∫ p in S, kinetic (shearVec p)) ≤
      (∫ t in Ioc 0 s, ∫ x in W t, b t * v t x 0) + η

variable {S U : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}
  {b a q h : ℝ → ℝ} {ε η s t : ℝ} {T : ℝ → Vec → Axis → Vec} {d : ℝ → Vec → ℝ}

theorem moments_zero {u : Vec → Vec} (hk : IsCompact U) (hu : ContinuousOn u U) :
    Moments U u 0 0 := by
  have hi (j : Axis) : ContinuousOn (fun x => u x j) U :=
    (continuous_apply j).comp_continuousOn hu
  exact ⟨hk,fun j => (hi j).integrableOn_compact hk,
    fun i j => ((hi i).mul (hi j)).integrableOn_compact hk,fun _ _ => integrable_zero _ _ _,
    integrable_zero _ _ _, Filter.Eventually.of_forall (fun _ => by simp)⟩

theorem relax (hw : Dissipative S W v b) : Relaxed S W v b 0 0 0 where
  initial := hw.initial
  slices t ht := moments_zero (hw.compact t ht) (hw.velocity t ht)
  force := hw.force
  mass := hw.mass
  momentum j s hs φ hφ := by
    simpa [momRate] using hw.momentum j s hs φ hφ
  energy s hs := by simpa using hw.energy s hs

theorem start_compact (hw : Relaxed S W v b T d η) : IsCompact S := by
  rw [← hw.initial]
  exact (hw.slices 0 ⟨le_rfl,zero_le_one⟩).compact

theorem layer_bound (z : ℝ) : |layer z| ≤ 1/2 := by
  have ha : -1 ≤ clip z := le_min (by norm_num) (le_max_left _ _)
  have hb : clip z ≤ 1 := min_le_left _ _
  unfold layer
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem profile_bound (hh : SmoothLayer h ε) (hε : ε ≤ 1) (z : ℝ) : |h z| ≤ 3/2 := by
  have h1 := abs_le.mp (layer_bound z)
  have h2 := abs_le.mp (hh.close z)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def energyTest (q h : ℝ → ℝ) (z : ℝ × Vec) := ((q z.1)^2 + (h (z.2 2))^2)/2
def axial (q : ℝ → ℝ) (z : ℝ × Vec) := q z.1
def lateral (h : ℝ → ℝ) (z : ℝ × Vec) := h (z.2 2)

theorem axial_c1 (hp : Primitive b a q) : ContDiff ℝ 1 (axial q) := hp.cq.comp contDiff_fst

theorem lateral_c1 (hh : SmoothLayer h ε) : ContDiff ℝ 1 (lateral h) :=
  hh.smooth.comp ((contDiff_apply ℝ ℝ 2).comp contDiff_snd)

theorem energyTest_c1 (hp : Primitive b a q) (hh : SmoothLayer h ε) :
    ContDiff ℝ 1 (energyTest q h) :=
  (((axial_c1 hp).pow 2).add ((lateral_c1 hh).pow 2)).div_const 2

theorem axial_rate (hp : Primitive b a q) (ht : t ∈ Window) (x u : Vec) (r : ℝ) :
    fderiv ℝ (axial q) (t,x) (r,u) = b t * r := by
  have hf := ((axial_c1 hp).differentiable le_rfl (t,x)).hasFDerivAt.hasLineDerivAt (r,u)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const r).const_add t
  have he : HasDerivAt q (b t) (t+0*r) := by simpa using hp.dq t ht
  simpa using hf.unique (he.comp 0 hd)

theorem lateral_rate (hh : SmoothLayer h ε) (t : ℝ) (x u : Vec) (r : ℝ) :
    fderiv ℝ (lateral h) (t,x) (r,u) = deriv h (x 2) * u 2 := by
  have hf := ((lateral_c1 hh).differentiable le_rfl (t,x)).hasFDerivAt.hasLineDerivAt (r,u)
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const (u 2)).const_add (x 2)
  have he : HasDerivAt h (deriv h (x 2)) (x 2+0*u 2) := by
    simpa using (hh.smooth.differentiable le_rfl (x 2)).hasDerivAt
  simpa using hf.unique (he.comp 0 hd)

theorem energyTest_rate (hp : Primitive b a q) (hh : SmoothLayer h ε)
    (ht : t ∈ Window) (x u : Vec) :
    fderiv ℝ (energyTest q h) (t,x) (1,u) = q t * b t + h (x 2) * deriv h (x 2) * u 2 := by
  have hf := ((energyTest_c1 hp hh).differentiable le_rfl (t,x)).hasFDerivAt.hasLineDerivAt (1,u)
  have hq := ((axial_c1 hp).differentiable le_rfl (t,x)).hasFDerivAt.hasLineDerivAt (1,u)
  have hv := ((lateral_c1 hh).differentiable le_rfl (t,x)).hasFDerivAt.hasLineDerivAt (1,u)
  rw [axial_rate hp ht] at hq
  rw [lateral_rate hh] at hv
  have hg := hf.unique (((hq.pow 2).add (hv.pow 2)).div_const 2)
  rw [hg]
  simp [axial,lateral]
  ring

end MomentBounds

section RelativeEnergy

variable {S U : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}
  {b a q h : ℝ → ℝ} {ε η s t : ℝ} {T : ℝ → Vec → Axis → Vec} {d : ℝ → Vec → ℝ}
  {u : Vec → Vec} {B : Vec → Axis → Vec} {e : Vec → ℝ}

def rel (q h : ℝ → ℝ) (t : ℝ) (u : Vec → Vec) (e : Vec → ℝ) (x : Vec) :=
  ((Equations.kinetic (u x) + e x) + energyTest q h (t,x))
    - axial q (t,x) * u x 0 - lateral h (t,x) * u x 1

theorem rel_eq (q h : ℝ → ℝ) (t : ℝ) (u : Vec → Vec) (e : Vec → ℝ) (x : Vec) :
    rel q h t u e x = e x +
      ((u x 0 - q t)^2 + (u x 1 - h (x 2))^2 + (u x 2)^2)/2 := by
  simp only [rel,Equations.kinetic,Fin.sum_univ_three,energyTest,axial,lateral]
  ring

theorem rel_nonneg {x : Vec} (hn : 0 ≤ e x) (q h : ℝ → ℝ) (t : ℝ) (u : Vec → Vec) :
    0 ≤ rel q h t u e x := by
  rw [rel_eq]
  positivity

theorem kinetic_int (hm : Moments U u B e) : IntegrableOn (fun x => Equations.kinetic (u x)) U := by
  simp only [Equations.kinetic, Fin.sum_univ_three, sq]
  exact (((hm.second 0 0).add (hm.second 1 1)).add (hm.second 2 2)).div_const _

theorem h_int (hm : Moments U u B e) (hh : Continuous h)
    (hc : ∃ c, ∀ z, |h z| ≤ c) : IntegrableOn (fun x => lateral h (t,x) * u x 1) U := by
  obtain ⟨c,hb⟩ := hc
  exact (hm.first 1).bdd_mul (hh.comp (continuous_apply 2)).aestronglyMeasurable
    ⟨c,fun x => by rw [Real.norm_eq_abs];exact hb _⟩

theorem slice_int (hm : Moments U u B e) (q : ℝ → ℝ) (t : ℝ)
    (hh : Continuous h) : IntegrableOn (fun x => energyTest q h (t,x)) U :=
  (show Continuous (fun x : Vec => energyTest q h (t,x)) from
    by simp only [energyTest];fun_prop).continuousOn.integrableOn_compact
      hm.compact

theorem rel_int (hm : Moments U u B e) (q : ℝ → ℝ) (t : ℝ) (hh : Continuous h)
    (hc : ∃ c, ∀ z, |h z| ≤ c) : IntegrableOn (rel q h t u e) U := by
  exact ((((kinetic_int hm).add hm.defect).add (slice_int hm q t hh)).sub
    ((hm.first 0).const_mul (q t))).sub (h_int (t := t) hm hh hc)

theorem integral_four {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g j k : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hj : Integrable j μ) (hk : Integrable k μ) :
    (∫ x, f x + g x - j x - k x ∂μ) =
      ((∫ x, f x ∂μ) + ∫ x, g x ∂μ) - (∫ x, j x ∂μ) - ∫ x, k x ∂μ := by
  have hfg : Integrable (fun x => f x + g x) μ := hf.add hg
  have hfgj : Integrable (fun x => f x + g x - j x) μ := hfg.sub hj
  rw [integral_sub hfgj hk,integral_sub hfg hj,integral_add hf hg]

theorem rel_expand (hm : Moments U u B e) (q : ℝ → ℝ) (t : ℝ) (hh : Continuous h)
    (hc : ∃ c, ∀ z, |h z| ≤ c) :
    (∫ x in U, rel q h t u e x) =
      ((∫ x in U, Equations.kinetic (u x) + e x) + ∫ x in U, energyTest q h (t,x)) -
      (∫ x in U, axial q (t,x) * u x 0) - ∫ x in U, lateral h (t,x) * u x 1 := by
  have hk : IntegrableOn (fun x => Equations.kinetic (u x) + e x) U :=
    (kinetic_int hm).add hm.defect
  have he := slice_int hm q t hh
  have hx : IntegrableOn (fun x => axial q (t,x) * u x 0) U := (hm.first 0).const_mul (q t)
  have hy := h_int (t := t) hm hh hc
  exact integral_four hk he hx hy

def coupling (h : ℝ → ℝ) (u : Vec → Vec) (B : Vec → Axis → Vec) (x : Vec) :=
  deriv h (x 2) * ((h (x 2) - u x 1) * u x 2 - B x 1 2)

theorem coupling_bound (hh : SmoothLayer h ε) (q : ℝ → ℝ) (t : ℝ) (x : Vec)
    (hn : |B x 1 2| ≤ e x) : |coupling h u B x| ≤ rel q h t u e x / 2 := by
  have hn' : |(h (x 2) - u x 1) * u x 2| ≤
      ((u x 1 - h (x 2))^2 + (u x 2)^2)/2 := by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (u x 1 - h (x 2) + u x 2),
      sq_nonneg (u x 1 - h (x 2) - u x 2)]
  rw [coupling,abs_mul,rel_eq]
  apply (mul_le_mul_of_nonneg_right (hh.slope _) (abs_nonneg _)).trans
  have hk := (abs_sub _ _).trans (add_le_add hn' hn)
  linarith only [hk,sq_nonneg (u x 0 - q t)]

theorem cancellation (v : ℝ → Vec → Vec) (T : ℝ → Vec → Axis → Vec)
    (hp : Primitive b a q) (hh : SmoothLayer h ε) (ht : t ∈ Window) (x : Vec) :
    b t * v t x 0 + rateAlong v (energyTest q h) t x -
      momRate v b T 0 (axial q) t x - momRate v b T 1 (lateral h) t x =
      coupling h (v t) (T t) x := by
  simp only [momRate,rateAlong,energyTest_rate hp hh ht,axial_rate hp ht,lateral_rate hh]
  simp +decide [axial,lateral,axis,Pi.single_apply,coupling]
  ring

end RelativeEnergy

section CrossTerms

variable {S U : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}
  {b a q h : ℝ → ℝ} {ε η s t : ℝ} {T : ℝ → Vec → Axis → Vec} {d : ℝ → Vec → ℝ}

def exchange (h : ℝ → ℝ) (W : ℝ → Set Vec) (v : ℝ → Vec → Vec)
    (T : ℝ → Vec → Axis → Vec) (t : ℝ) := ∫ x in W t, coupling h (v t) (T t) x

theorem rates (hw : Relaxed S W v b T d η) (hp : Primitive b a q)
    (hh : SmoothLayer h ε) (hε : ε ≤ 1) (ht : t ∈ Window) :
    IntegrableOn (fun x => b t * v t x 0) (W t) ∧
    IntegrableOn (rateAlong v (energyTest q h) t) (W t) ∧
    IntegrableOn (momRate v b T 0 (axial q) t) (W t) ∧
    IntegrableOn (momRate v b T 1 (lateral h) t) (W t) := by
  have hm := hw.slices t ht
  have hd : Continuous (fun x : Vec => deriv h (x 2)) :=
    (hh.smooth.continuous_deriv le_rfl).comp (continuous_apply 2)
  have hb (x : Vec) : ‖deriv h (x 2)‖ ≤ 1/2 := by rw [Real.norm_eq_abs];exact hh.slope _
  have hi : IntegrableOn (fun _ => q t * b t) (W t) :=
    integrableOn_const.mpr (.inr hm.compact.measure_lt_top)
  refine ⟨(hm.first 0).const_mul _,?_,?_,?_⟩
  · have hc : Continuous (fun x : Vec => h (x 2) * deriv h (x 2)) :=
      (hh.smooth.continuous.comp (continuous_apply 2)).mul hd
    have hl : ∀ x : Vec, ‖h (x 2) * deriv h (x 2)‖ ≤ (3/2)*(1/2) := by
      intro x
      rw [norm_mul,Real.norm_eq_abs (h _)]
      exact mul_le_mul (profile_bound hh hε _) (hb x) (norm_nonneg _) (by norm_num)
    have ee : rateAlong v (energyTest q h) t =
        fun x => q t * b t + h (x 2) * deriv h (x 2) * v t x 2 :=
      funext fun _ => energyTest_rate hp hh ht _ _
    rw [ee]
    exact hi.add ((hm.first 2).bdd_mul hc.aestronglyMeasurable ⟨_,hl⟩)
  · have ee : momRate v b T 0 (axial q) t = fun x => b t * v t x 0 + q t * b t := by
      funext x
      simp only [momRate,rateAlong,axial_rate hp ht]
      simp [axis,axial]
    rw [ee]
    exact ((hm.first 0).const_mul _).add hi
  · have ee : momRate v b T 1 (lateral h) t =
        fun x => deriv h (x 2) * (v t x 2 * v t x 1 + T t x 1 2) := by
      funext x
      simp only [momRate,rateAlong,lateral_rate hh]
      simp +decide [axis,Pi.single_apply]
      ring
    rw [ee]
    exact ((hm.second 2 1).add (hm.stress 1 2)).bdd_mul hd.aestronglyMeasurable ⟨_,hb⟩

theorem exchange_formula (hw : Relaxed S W v b T d η) (hp : Primitive b a q)
    (hh : SmoothLayer h ε) (hε : ε ≤ 1) (ht : t ∈ Window) :
    IntegrableOn (coupling h (v t) (T t)) (W t) ∧
    exchange h W v T t =
      ((∫ x in W t, b t * v t x 0) + ∫ x in W t, rateAlong v (energyTest q h) t x) -
      (∫ x in W t, momRate v b T 0 (axial q) t x) - ∫ x in W t, momRate v b T 1 (lateral h) t x := by
  obtain ⟨hf,hg,hj,hk⟩ := rates hw hp hh hε ht
  have he : coupling h (v t) (T t) = fun x =>
      b t * v t x 0 + rateAlong v (energyTest q h) t x -
      momRate v b T 0 (axial q) t x - momRate v b T 1 (lateral h) t x :=
    funext fun x => (cancellation v T hp hh ht x).symm
  unfold exchange
  rw [he]
  exact ⟨((hf.add hg).sub hj).sub hk,integral_four hf hg hj hk⟩

theorem exchange_le (hw : Relaxed S W v b T d η) (hp : Primitive b a q)
    (hh : SmoothLayer h ε) (hε : ε ≤ 1) (ht : t ∈ Window) :
    |exchange h W v T t| ≤ (∫ x in W t, rel q h t (v t) (d t) x) / 2 := by
  have hm := hw.slices t ht
  have hu := (exchange_formula hw hp hh hε ht).1
  have hv := rel_int hm q t hh.smooth.continuous ⟨_,profile_bound hh hε⟩
  unfold exchange
  rw [← integral_div]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hu.abs (hv.div_const 2) ?_)
  filter_upwards [hm.bound] with x hx
  exact coupling_bound hh q t x hx.2.1

theorem relative_budget (hw : Relaxed S W v b T d η) (hp : Primitive b a q)
    (hh : SmoothLayer h ε) (hε : ε ≤ 1) (hs : s ∈ Window) :
    IntegrableOn (exchange h W v T) (Ioc 0 s) ∧
    (∫ x in W s, rel q h s (v s) (d s) x) ≤
      (∫ p in S, rel q h 0 shearVec 0 p) + η + ∫ t in Ioc 0 s, exchange h W v T t := by
  obtain ⟨hf,ef⟩ := hw.energy s hs
  obtain ⟨hg,eg⟩ := hw.mass s hs _ (energyTest_c1 hp hh)
  obtain ⟨hj,ej⟩ := hw.momentum 0 s hs _ (axial_c1 hp)
  obtain ⟨hk,ek⟩ := hw.momentum 1 s hs _ (lateral_c1 hh)
  have he : EqOn (exchange h W v T) (fun t =>
      ((∫ x in W t, b t * v t x 0) + ∫ x in W t, rateAlong v (energyTest q h) t x) -
      (∫ x in W t, momRate v b T 0 (axial q) t x) - ∫ x in W t, momRate v b T 1 (lateral h) t x)
      (Ioc 0 s) :=
    fun _ ht => (exchange_formula hw hp hh hε ⟨ht.1.le,ht.2.trans hs.2⟩).2
  refine ⟨IntegrableOn.congr_fun (((hf.add hg).sub hj).sub hk) he.symm measurableSet_Ioc,?_⟩
  have hm := moments_zero (start_compact hw) shear_lip.continuous.continuousOn
  have hc : ∃ c, ∀ z, |h z| ≤ c := ⟨_,profile_bound hh hε⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he,integral_four hf hg hj hk,eg,ej,ek,
    rel_expand (hw.slices s hs) q s hh.smooth.continuous hc,rel_expand hm q 0 hh.smooth.continuous hc]
  simp only [Pi.zero_apply,add_zero]
  linarith only [ef]

end CrossTerms

section Stability

variable {S U : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}
  {b a q h : ℝ → ℝ} {ε η s t : ℝ} {T : ℝ → Vec → Axis → Vec} {d : ℝ → Vec → ℝ}

/-- Only the exchange term must be integrable in time. The trace energy
need not have any assumed regularity as a function of time. -/
theorem absorb {E J : ℝ → ℝ} {c : ℝ} (hJ : IntegrableOn J (Ioc 0 1))
    (h : ∀ t ∈ Window, E t ≤ c + ∫ u in Ioc 0 t, J u)
    (k : ∀ t ∈ Window, |J t| ≤ E t / 2) (hs : s ∈ Window) : E s ≤ 2*c := by
  let N := ∫ u in Ioc (0:ℝ) 1, |J u|
  have hn (t : ℝ) (ht : t ∈ Window) : E t ≤ c + N := by
    refine (h t ht).trans (add_le_add le_rfl ?_)
    have hsub : Ioc (0:ℝ) t ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ht.2
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    exact setIntegral_mono_set hJ.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      hsub.eventuallyLE
  have hu : N ≤ ∫ _ in Ioc (0:ℝ) 1, (c+N)/2 := by
    refine setIntegral_mono_on hJ.abs (integrableOn_const.mpr (.inr measure_Ioc_lt_top))
      measurableSet_Ioc ?_
    intro t ht
    have hh : t ∈ Window := ⟨ht.1.le,ht.2⟩
    exact (k t hh).trans (div_le_div_of_nonneg_right (hn t hh) (by norm_num))
  rw [setIntegral_const,Real.volume_real_Ioc] at hu
  norm_num at hu
  linarith only [hn s hs,hu]

theorem seed_bound (hk : IsCompact S) (hp : Primitive b a q)
    (hh : SmoothLayer h ε) (hε : ε ≤ 1) :
    (∫ p in S, rel q h 0 shearVec 0 p) ≤ volume.real S * (ε^2/2) := by
  have hm := moments_zero hk shear_lip.continuous.continuousOn
  have hi := rel_int hm q 0 hh.smooth.continuous ⟨_,profile_bound hh hε⟩
  have he : (∫ _ in S, ε^2/2) = volume.real S * (ε^2/2) := by rw [setIntegral_const,smul_eq_mul]
  rw [← he]
  refine setIntegral_mono_on hi (integrableOn_const.mpr (.inr hk.measure_lt_top)) hk.measurableSet ?_
  intro p _
  have hb : (layer (p 2) - h (p 2))^2 ≤ ε^2 := by
    rw [← sq_abs,abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh.close _) 2
  rw [rel_eq]
  simp +decide [shearVec,transverse,Pi.single_apply,hp.q0]
  exact div_le_div_of_nonneg_right hb (by norm_num)

theorem smooth_estimate (hw : Relaxed S W v b T d η) (hp : Primitive b a q)
    (hh : SmoothLayer h ε) (hε : ε ≤ 1) (hs : s ∈ Window) :
    (∫ x in W s, rel q h s (v s) (d s) x) ≤ 2*η + volume.real S * ε^2 := by
  let E := fun t => ∫ x in W t, rel q h t (v t) (d t) x
  have hi := (relative_budget hw hp hh hε (show (1:ℝ) ∈ Window from ⟨zero_le_one,le_rfl⟩)).1
  have hg := absorb (E := E) hi (fun _ ht => (relative_budget hw hp hh hε ht).2)
    (fun _ ht => exchange_le hw hp hh hε ht) hs
  change E s ≤ _
  linarith only [hg,seed_bound (start_compact hw) hp hh hε]

theorem layer_cont : Continuous layer := by
  unfold layer clip
  fun_prop

theorem compare_layers (hh : SmoothLayer h ε) (hε : ε ≤ 1)
    (q : ℝ → ℝ) (t : ℝ) (u : Vec → Vec) (e : Vec → ℝ) (x : Vec) :
    rel q layer t u e x ≤ rel q h t u e x + ε * (|u x 1|+1) := by
  have hc := hh.close (x 2)
  have hn := (abs_nonneg _).trans hc
  have hz : |u x 1 - (h (x 2) + layer (x 2))/2| ≤ |u x 1| + 1 := by
    apply (abs_sub _ _).trans
    apply add_le_add le_rfl
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have ha := abs_add_le (h (x 2)) (layer (x 2))
    linarith only [ha,layer_bound (x 2),profile_bound hh hε (x 2)]
  have ha := mul_le_mul hc hz (abs_nonneg _) hn
  rw [← abs_mul] at ha
  rw [rel_eq,rel_eq]
  linarith only [(le_abs_self _).trans ha]

theorem transfer_estimate (hw : Relaxed S W v b T d η) (hp : Primitive b a q)
    (hh : SmoothLayer h ε) (hε : ε ≤ 1) (hs : s ∈ Window) :
    (∫ x in W s, rel q layer s (v s) (d s) x) ≤
      2*η + ε * (volume.real S + ∫ x in W s, |v s x 1|+1) := by
  have hm := hw.slices s hs
  have hi := rel_int hm q s layer_cont ⟨_,layer_bound⟩
  have hj := rel_int hm q s hh.smooth.continuous ⟨_,profile_bound hh hε⟩
  have hv : IntegrableOn (fun x => |v s x 1|+1) (W s) :=
    (hm.first 1).abs.add (integrableOn_const.mpr (.inr hm.compact.measure_lt_top))
  have hk := hv.const_mul ε
  have he : (∫ x in W s, rel q layer s (v s) (d s) x) ≤
      ∫ x in W s, rel q h s (v s) (d s) x + ε * (|v s x 1|+1) :=
    integral_mono hi (hj.add hk) (compare_layers hh hε q s (v s) (d s))
  rw [integral_add hj hk,integral_const_mul] at he
  have hu : ε^2 ≤ ε := by
    have hn := (abs_nonneg _).trans (hh.close 0)
    nlinarith
  linarith only [he,smooth_estimate hw hp hh hε hs,
    mul_le_mul_of_nonneg_left hu (measureReal_nonneg (μ := volume) (s := S))]

theorem arbitrary_scale {x y c : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → x ≤ y + ε*c) :
    x ≤ y := by
  apply le_of_forall_pos_le_add
  intro r hr
  let ε := min 1 (r/(|c|+1))
  have he : 0 < ε := by unfold ε;positivity
  refine (h ε he (min_le_left _ _)).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)) he.le).trans
    ((le_div_iff₀ (by positivity : 0 < |c|+1)).mp (min_le_right _ _))

theorem stability (hw : Relaxed S W v b T d η) (hp : Primitive b a q) (hs : s ∈ Window) :
    (∫ x in W s, rel q layer s (v s) (d s) x) ≤ 2*η := by
  apply arbitrary_scale (c := volume.real S + ∫ x in W s, |v s x 1|+1)
  intro ε he hε
  obtain ⟨h,hh⟩ := smooth_layer he
  exact transfer_estimate hw hp hh hε hs

end Stability

section Rigidity

variable {S U : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}
  {b a q h : ℝ → ℝ} {ε η s t : ℝ} {T : ℝ → Vec → Axis → Vec} {d : ℝ → Vec → ℝ}

/-- The comparison energy is ordinary squared Euclidean velocity error divided
by two plus the unresolved energy density. -/
theorem relative_form (q : ℝ → ℝ) (t : ℝ) (u : Vec → Vec) (e : Vec → ℝ) (x : Vec) :
    rel q layer t u e x = e x + Equations.kinetic (u x - field q t x) := by
  rw [rel_eq]
  simp +decide [Equations.kinetic,Fin.sum_univ_three,field,layer,shearVec,
    transverse,axis,Pi.single_apply]

theorem kinetic_separates {u : Vec} (hz : Equations.kinetic u ≤ 0) : u = 0 := by
  rw [Equations.kinetic,Fin.sum_univ_three] at hz
  funext j
  fin_cases j <;> simp <;> nlinarith [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]

theorem vanishing (hw : Relaxed S W v b T d 0) (hp : Primitive b a q) (hs : s ∈ Window) :
    ∀ᵐ x ∂volume.restrict (W s),
      v s x = field q s x ∧ d s x = 0 ∧ T s x = 0 := by
  have hm := hw.slices s hs
  have hi := rel_int hm q s layer_cont ⟨_,layer_bound⟩
  have hn : 0 ≤ᵐ[volume.restrict (W s)] rel q layer s (v s) (d s) := by
    filter_upwards [hm.bound] with x hx
    exact rel_nonneg hx.1 q layer s (v s)
  have hu := stability hw hp hs
  rw [mul_zero] at hu
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm hu (integral_nonneg_of_ae hn))
  filter_upwards [hz,hm.bound] with x hx hb
  change rel q layer s (v s) (d s) x = 0 at hx
  rw [relative_form] at hx
  have he := kinetic_separates (u := v s x - field q s x) (by linarith only [hb.1,hx])
  rw [he,Equations.kinetic] at hx
  simp at hx
  refine ⟨sub_eq_zero.mp he,hx,?_⟩
  funext i j
  have h := hb.2.2 i j
  rw [hx,mul_zero] at h
  exact abs_nonpos_iff.mp h

theorem mass_congr {u : ℝ → Vec → Vec} (hm : Mass S W v)
    (he : ∀ t ∈ Window, v t =ᵐ[volume.restrict (W t)] u t) : Mass S W u := by
  intro s hs φ hφ
  have hh : EqOn (fun t => ∫ x in W t, rateAlong v φ t x)
      (fun t => ∫ x in W t, rateAlong u φ t x) (Ioc 0 s) := by
    intro t ht
    apply integral_congr_ae
    filter_upwards [he t ⟨ht.1.le,ht.2.trans hs.2⟩] with x hx
    simp only [rateAlong,hx]
  obtain ⟨hi,ha⟩ := hm s hs φ hφ
  exact ⟨hi.congr_fun hh measurableSet_Ioc,(setIntegral_congr_fun measurableSet_Ioc hh).symm.trans ha⟩

/-- No pointwise representative of the unknown velocity is needed to recover
the support. Substitution in the mass equation is slice-wise. -/
theorem canonical (hw : Relaxed S W v b T d 0) (hp : Primitive b a q) :
    Evolution S W (field q) b := by
  have hc (t : ℝ) (ht : t ∈ Window) := (hw.slices t ht).compact
  have hv (t : ℝ) (_ : t ∈ Window) : ContinuousOn (field q t) (W t) :=
    (shear_lip.continuous.add continuous_const).continuousOn
  have hm : Mass S W (field q) := mass_congr hw.mass fun t ht =>
    (vanishing hw hp ht).mono (fun _ hx => hx.1)
  have hs := transport_support (start_compact hw) hc hm hp (fun _ _ => fun _ _ => rfl)
  exact ⟨hc,hv,hw.initial,hw.force,(classify hc hv hw.initial hp).mpr
    (fun t ht => ⟨hs t ht,fun _ _ => rfl⟩)⟩

theorem carrier_eq {U : Set Vec} (hk : IsCompact U) {f g : Vec → Vec}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : f =ᵐ[volume.restrict U] g) : EqOn f g (carrier U) := by
  have hc := hk.isClosed.isClosed_eq hf hg
  have h := carrier_minimal hc ((ae_restrict_mem hk.measurableSet).and he)
  exact fun _ hx => (h hx).2

/-- Equivalence of the two weak formulations for continuous velocities on
each compact slice. Only a single global energy inequality per terminal time is used. -/
theorem kinetic_iff : Dissipative S W v b ↔ Evolution S W v b := by
  refine ⟨fun hw => ?_,euler_of_kinetic⟩
  obtain ⟨a,q,hp⟩ := primitives hw.force
  have hu := canonical (relax hw) hp
  refine ⟨hw.compact,hw.velocity,hw.initial,hw.force,
    (classify hw.compact hw.velocity hw.initial hp).mpr ?_⟩
  intro t ht
  exact ⟨(identify hu hp ht).1,carrier_eq (hw.compact t ht) (hw.velocity t ht)
    (hu.velocity t ht) ((vanishing (relax hw) hp ht).mono (fun _ hx => hx.1))⟩

theorem energy_equality (hw : Dissipative S W v b) (hs : s ∈ Window) :
    (∫ x in W s, Equations.kinetic (v s x)) - (∫ p in S, Equations.kinetic (shearVec p)) =
      ∫ t in Ioc 0 s, ∫ x in W t, b t * v t x 0 :=
  (global_energy (kinetic_iff.mp hw) hs).2

end Rigidity

section Observation

variable {S U : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}
  {b a q h : ℝ → ℝ} {ε η s t : ℝ} {T : ℝ → Vec → Axis → Vec} {d : ℝ → Vec → ℝ}

theorem mass_preserved (hw : Mass S W v) (ht : t ∈ Window) :
    volume.real (W t) = volume.real S := by
  have hu := (hw t ht (fun _ => 1) contDiff_const).2
  apply sub_eq_zero.mp
  simpa [rateAlong,setIntegral_const] using hu.symm

theorem measured (hw : Relaxed S W v b T d 0) (hp : Primitive b a q)
    (hm : 0 < volume.real S) (ht : t ∈ Window) :
    (supportLoad W t,(∫ x in W t, v t x 0) / volume.real S) =
      ((drive (carrier S) t (a t,q t)).2,q t) := by
  apply Prod.ext
  · have hs := (identify (canonical hw hp) hp ht).1
    simp only [response,supportLoad,loadAt,hs]
  · have he : (∫ x in W t, v t x 0) = ∫ _ in W t, q t := by
      apply integral_congr_ae
      filter_upwards [vanishing hw hp ht] with x hx
      simp +decide [hx.1,field,axis,transverse,shearVec,Pi.single_apply]
    simp only [he,setIntegral_const,smul_eq_mul,mass_preserved hw.mass ht]
    field_simp [hm.ne']

theorem raw_family {θ : ℝ} (hθ : θ ∈ Window) :
    Dissipative Ghost.box (Ghost.region θ) (field (Ghost.impulse θ)) (loadAt (Ghost.region θ)) :=
  euler_of_kinetic (Ghost.family hθ)

end Observation

section ControllerClass

/-- At one instant each phase reports a distance and a mass-averaged axial velocity. -/
abbrev Signals (I : Type) := I → ℝ × ℝ

structure Controller {I : Type} [Fintype I]
    (F : ℝ → Signals I → I → ℝ) (K : ℝ≥0) : Prop where
  lip : ∀ t ∈ Window, LipschitzWith K (F t)
  time : ∀ z, ContinuousOn (fun t => F t z) Window

end ControllerClass

section Paths

variable {I : Type} [Fintype I] {S : I → Set Vec}
  {F : ℝ → Signals I → I → ℝ} {K : ℝ≥0} {t s : ℝ} {z : ℝ → Signals I}

def readings (S : I → Set Vec) (t : ℝ) (z : Signals I) : Signals I :=
  fun i => ((drive (carrier (S i)) t (z i)).2,(z i).2)

def assemble (z : Signals I) (b : I → ℝ) : Signals I := fun i => ((z i).2,b i)

def dynamics (S : I → Set Vec) (F : ℝ → Signals I → I → ℝ) (t : ℝ) (z : Signals I) :=
  assemble z (F t (readings S t z))

theorem readings_lip (S : I → Set Vec) (ht : t ∈ Window) (x y : Signals I) :
    dist (readings S t x) (readings S t y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have h := (drive_lip (carrier (S i)) t ht).dist_le_mul (x i) (y i)
  rw [NNReal.coe_one,one_mul,Prod.dist_eq] at h
  rw [Prod.dist_eq]
  exact (max_le (max_le_iff.mp h).2 (max_le_iff.mp h).1).trans (dist_le_pi_dist x y i)

theorem dynamics_lip (S : I → Set Vec) (hf : Controller F K) :
    Spatial (dynamics S F) (max 1 K) 0 1 := by
  intro t ht
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Prod.dist_eq,NNReal.coe_max,NNReal.coe_one]
  have hi := dist_le_pi_dist x y i
  rw [Prod.dist_eq] at hi
  refine max_le ((max_le_iff.mp hi).2.trans (le_mul_of_one_le_left dist_nonneg
    (le_max_left _ _))) ?_
  exact ((dist_le_pi_dist (F t (readings S t x)) (F t (readings S t y)) i).trans
    ((hf.lip t ht).dist_le_mul _ _)).trans
      (mul_le_mul (le_max_right _ _) (readings_lip S ht x y) dist_nonneg (by positivity))

omit [Fintype I] in
theorem readings_cont (S : I → Set Vec) (hc : ContinuousOn z Window) :
    ContinuousOn (fun t => readings S t (z t)) Window := by
  apply continuousOn_pi.mpr
  intro i
  have hi := continuousOn_pi.mp hc i
  exact (drive_cont (carrier (S i)) hi).snd.prodMk hi.snd

theorem evaluated_cont (S : I → Set Vec) (hf : Controller F K) (hc : ContinuousOn z Window) :
    ContinuousOn (fun t => F t (readings S t (z t))) Window := by
  have hj : ContinuousOn (fun p : Signals I × ℝ => F p.2 p.1) (univ ×ˢ Window) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith _ K (fun p _ => hf.time p)
      (fun t ht => (hf.lip t ht).lipschitzOnWith)
  exact hj.comp ((readings_cont S hc).prodMk continuousOn_id) (fun _ ht => ⟨trivial,ht⟩)

theorem dynamics_time (S : I → Set Vec) (hf : Controller F K) : Temporal (dynamics S F) 0 1 := by
  intro r
  have hh := evaluated_cont S hf (continuousOn_const (c := r))
  exact continuousOn_pi.mpr fun i => continuousOn_const.prodMk (continuousOn_pi.mp hh i)

def X (z : ℝ → Signals I) (i : I) (t : ℝ) := (z t i).1
def Q (z : ℝ → Signals I) (i : I) (t : ℝ) := (z t i).2
def B (S : I → Set Vec) (F : ℝ → Signals I → I → ℝ) (z : ℝ → Signals I) (i : I) (t : ℝ) :=
  F t (readings S t (z t)) i

theorem phases (S : I → Set Vec) (hf : Controller F K) :
    ∃ z : ℝ → Signals I, z 0 = 0 ∧ Track (dynamics S F) 0 1 z ∧
      ∀ i, Primitive (B S F z i) (X z i) (Q z i) := by
  obtain ⟨r,h0,hr⟩ := exists_track zero_le_one (dynamics_lip S hf) (dynamics_time S hf) 0
  have hb := evaluated_cont S hf (exact_track hr).cont
  choose a q hp using fun i => primitives (b := B S F r i) (continuousOn_pi.mp hb i)
  let y := fun t i => (a i t,q i t)
  have he : EqOn y r Window := by
    intro t ht
    funext i
    have hi (s : ℝ) (hs : s ∈ Window) := hasDerivWithinAt_pi.mp (hr s hs) i
    have hq : EqOn (Q r i) (q i) Window :=
      equal_primitive (by simp [Q,h0]) (hp i).q0 (fun s hs =>
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hi s hs)) (hp i).dq
    have ha : EqOn (X r i) (a i) Window :=
      equal_primitive (d := q i) (by simp [X,h0]) (hp i).a0 (fun s hs =>
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hi s hs)).congr_deriv
          (hq hs)) (hp i).da
    exact Prod.ext (ha ht).symm (hq ht).symm
  refine ⟨y,(he (show (0:ℝ) ∈ Window from ⟨le_rfl,zero_le_one⟩)).trans h0,?_,?_⟩
  · intro t ht
    exact ((hr t ht).congr_of_mem he ht).congr_deriv (by rw [he ht])
  · intro i
    apply change_load (hp i)
    intro t ht
    simp only [B,he ht]

end Paths

section Interaction

/-- All five entries in each phase are unknown functions. -/
structure History (I : Type) where
  region : I → ℝ → Set Vec
  velocity : I → ℝ → Vec → Vec
  accel : I → ℝ → ℝ
  stress : I → ℝ → Vec → Axis → Vec
  extra : I → ℝ → Vec → ℝ

variable {I : Type} [Fintype I] {S : I → Set Vec}
  {F : ℝ → Signals I → I → ℝ} {K : ℝ≥0} {t s : ℝ} {z : ℝ → Signals I} {H G : History I}

def observed (S : I → Set Vec) (H : History I) (t : ℝ) : Signals I :=
  fun i => (supportLoad (H.region i) t,
    (∫ x in H.region i t, H.velocity i t x 0) / volume.real (S i))

/-- The definition imposes no trajectory, transport map, graph law or velocity ansatz. -/
structure Interacting (S : I → Set Vec) (F : ℝ → Signals I → I → ℝ) (H : History I) : Prop where
  weak : ∀ i, Relaxed (S i) (H.region i) (H.velocity i) (H.accel i) (H.stress i) (H.extra i) 0
  law : ∀ t ∈ Window, ∀ i, H.accel i t = F t (observed S H t) i

structure Reduction (S : I → Set Vec) (F : ℝ → Signals I → I → ℝ) (H : History I)
    (z : ℝ → Signals I) : Prop where
  start : z 0 = 0
  path : Track (dynamics S F) 0 1 z
  prim : ∀ i, Primitive (H.accel i) (X z i) (Q z i)
  obs : ∀ t ∈ Window, observed S H t = readings S t (z t)

theorem reduce_system (hu : Interacting S F H) (hm : ∀ i, 0 < volume.real (S i)) :
    ∃ z, Reduction S F H z := by
  choose a q hp using fun i => primitives (hu.weak i).force
  let y : ℝ → Signals I := fun t i => (a i t,q i t)
  have he (s : ℝ) (hs : s ∈ Window) : observed S H s = readings S s (y s) :=
    funext fun i => measured (hu.weak i) (hp i) (hm i) hs
  refine ⟨y,funext (fun i => Prod.ext (hp i).a0 (hp i).q0),?_,hp,he⟩
  intro t ht
  apply hasDerivWithinAt_pi.mpr
  intro i
  have hb := hu.law t ht i
  rw [he t ht] at hb
  exact (((hp i).da t ht).prodMk (((hp i).dq t ht).congr_deriv hb)).hasDerivWithinAt

def liftSystem (S : I → Set Vec) (F : ℝ → Signals I → I → ℝ) (z : ℝ → Signals I) :
    History I where
  region i t := flow (X z i) t '' S i
  velocity i := field (Q z i)
  accel := B S F z
  stress := 0
  extra := 0

omit [Fintype I] in
theorem lift_weak (i : I) (hc : IsCompact (S i)) (hp : Primitive (B S F z i) (X z i) (Q z i)) :
    let H := liftSystem S F z
    Relaxed (S i) (H.region i) (H.velocity i) (H.accel i) (H.stress i) (H.extra i) 0 := by
  exact relax (euler_of_kinetic (evolving hc hp))

omit [Fintype I] in
theorem close_law (hm : ∀ i, 0 < volume.real (S i))
    (hw : ∀ i, Relaxed (S i) (H.region i) (H.velocity i) (H.accel i) (H.stress i) (H.extra i) 0)
    (hp : ∀ i, Primitive (H.accel i) (X z i) (Q z i))
    (hb : H.accel = B S F z) : Interacting S F H := by
  refine ⟨hw,?_⟩
  intro t ht i
  let p : Signals I := fun i => (X z i t,Q z i t)
  have he' : observed S H t = readings S t p :=
    funext fun j => measured (hw j) (hp j) (hm j) ht
  have he := he'.trans (congrArg (readings S t) (show p = z t from rfl))
  exact (congrArg (fun f : I → ℝ → ℝ => f i t) hb).trans
    (congrArg (fun r => F t r i) he.symm)

theorem interacting_exists (hc : ∀ i, IsCompact (S i)) (hm : ∀ i, 0 < volume.real (S i))
    (hf : Controller F K) : ∃ H, Interacting S F H := by
  obtain ⟨y,-,-,hp⟩ := phases S hf
  refine ⟨liftSystem S F y,close_law (z := y) hm (fun i => lift_weak i (hc i) (hp i)) ?_ rfl⟩
  exact hp

end Interaction

section Uniqueness

variable {I : Type} [Fintype I] {S : I → Set Vec}
  {F : ℝ → Signals I → I → ℝ} {K : ℝ≥0} {t s : ℝ} {z : ℝ → Signals I} {H G : History I}

/-- Equality at every time, up to sets of spatial volume zero. -/
def Same (S : I → Set Vec) (H G : History I) : Prop :=
  ∀ t ∈ Window, observed S H t = observed S G t ∧ ∀ i,
    H.accel i t = G.accel i t ∧ carrier (H.region i t) = carrier (G.region i t) ∧
    (∀ᵐ x ∂volume.restrict (H.region i t),
      H.velocity i t x = G.velocity i t x ∧ H.stress i t x = 0 ∧ G.stress i t x = 0 ∧
        H.extra i t x = 0 ∧ G.extra i t x = 0)

theorem interacting_unique (hm : ∀ i, 0 < volume.real (S i)) (hf : Controller F K)
    (hu : Interacting S F H) (hv : Interacting S F G) : Same S H G := by
  obtain ⟨y,hy⟩ := reduce_system hu hm
  obtain ⟨w,hw⟩ := reduce_system hv hm
  intro t ht
  have he := EvolveMotion.unique (dynamics_lip S hf) hy.path hw.path
    (hy.start.trans hw.start.symm) ht
  have ho := (hy.obs t ht).trans ((congrArg (readings S t) he).trans (hw.obs t ht).symm)
  refine ⟨ho,fun i => ⟨(hu.law t ht i).trans ((congrArg (fun r => F t r i) ho).trans
    (hv.law t ht i).symm),?_⟩⟩
  have hs : carrier (H.region i t) = carrier (G.region i t) := by
    rw [(identify (canonical (hu.weak i) (hy.prim i)) (hy.prim i) ht).1,
      (identify (canonical (hv.weak i) (hw.prim i)) (hw.prim i) ht).1]
    simp only [flow,X,he]
  refine ⟨hs,?_⟩
  have hv' := vanishing (hv.weak i) (hw.prim i) ht
  rw [Measure.restrict_congr_set (carrier_ae ((hv.weak i).slices t ht).compact.isClosed).symm,
    ← hs,Measure.restrict_congr_set (carrier_ae ((hu.weak i).slices t ht).compact.isClosed)] at hv'
  filter_upwards [vanishing (hu.weak i) (hy.prim i) ht,hv'] with x hx gx
  exact ⟨by simp only [hx.1,gx.1,field,Q,he],hx.2.2,gx.2.2,hx.2.1,gx.2.1⟩

theorem wellposed (hc : ∀ i, IsCompact (S i)) (hm : ∀ i, 0 < volume.real (S i))
    (hf : Controller F K) :
    ∃ H, Interacting S F H ∧ ∀ G, Interacting S F G → Same S H G := by
  obtain ⟨H,h⟩ := interacting_exists hc hm hf
  exact ⟨H,h,fun _ => interacting_unique hm hf h⟩

end Uniqueness

section Drag

variable {I : Type} [Fintype I] {m : I → ℝ} {κ : I → I → ℝ}

/-- Net axial force from pairwise velocity differences. -/
def dragForce (κ : I → I → ℝ) (z : Signals I) (i : I) : ℝ :=
  ∑ j, κ i j * ((z j).2 - (z i).2)

/-- The first signal is an external acceleration. Only the second enters the drag. -/
def dragLaw (m : I → ℝ) (κ : I → I → ℝ) (_ : ℝ) (z : Signals I) (i : I) : ℝ :=
  (z i).1 + dragForce κ z i / m i

/-- Count each unordered pair once in the symmetric case. -/
def dragHeat (κ : I → I → ℝ) (z : Signals I) : ℝ :=
  (∑ i, ∑ j, κ i j * ((z j).2 - (z i).2) ^ 2) / 2

def dragK (m : I → ℝ) (κ : I → I → ℝ) : ℝ≥0 :=
  Finset.univ.sup fun i => Real.toNNReal (1 + 2 * (∑ j, κ i j) / m i)

theorem dragForce_error (hk : ∀ i j, 0 ≤ κ i j) (z w : Signals I) {ε : ℝ}
    (hq : ∀ i, |(z i).2 - (w i).2| ≤ ε) (i : I) :
    |dragForce κ z i - dragForce κ w i| ≤ (∑ j, κ i j) * (2 * ε) := by
  unfold dragForce
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hk i j)]
  apply mul_le_mul_of_nonneg_left _ (hk i j)
  rw [two_mul]
  have h := dist_sub_sub_le (z j).2 (z i).2 (w j).2 (w i).2
  simp only [Real.dist_eq] at h
  exact h.trans (add_le_add (hq j) (hq i))

theorem drag_controller (hm : ∀ i, 0 < m i) (hk : ∀ i j, 0 ≤ κ i j) :
    Controller (dragLaw m κ) (dragK m κ) where
  time := fun _ => continuousOn_const
  lip := by
    intro _ _
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [dist_pi_le_iff (mul_nonneg (dragK m κ).coe_nonneg dist_nonneg)]
    intro i
    have hs (j : I) := dist_le_pi_dist z w j
    simp only [Prod.dist_eq] at hs
    have hq (j : I) : |(z j).2 - (w j).2| ≤ dist z w := by
      rw [← Real.dist_eq]
      exact (le_max_right _ _).trans (hs j)
    have hK : 1 + 2 * (∑ j, κ i j) / m i ≤ (dragK m κ : ℝ) :=
      (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun a => Real.toNNReal (1 + 2 * (∑ j, κ a j) / m a))
          (Finset.mem_univ i)))
    unfold dragLaw
    apply (dist_add_add_le _ _ _ _).trans
    calc
      _ ≤ dist z w + ((∑ j, κ i j) * (2 * dist z w)) / m i := by
        refine add_le_add ((le_max_left _ _).trans (hs i)) ?_
        rw [Real.dist_eq, div_sub_div_same, abs_div, abs_of_pos (hm i)]
        exact div_le_div_of_nonneg_right (dragForce_error hk z w hq i) (hm i).le
      _ = (1 + 2 * (∑ j, κ i j) / m i) * dist z w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK dist_nonneg

theorem drag_balance (hm : ∀ i, 0 < m i) (κ : I → I → ℝ) (t : ℝ) (z : Signals I) (i : I) :
    m i * (dragLaw m κ t z i - (z i).1) = dragForce κ z i := by
  rw [dragLaw, add_sub_cancel_left, mul_div_cancel₀ _ (hm i).ne']

theorem drag_pairing (hs : ∀ i j, κ i j = κ j i) (z : Signals I) (p : I → ℝ) :
    2 * (∑ i, p i * dragForce κ z i) =
      ∑ i, ∑ j, (p i - p j) * κ i j * ((z j).2 - (z i).2) := by
  rw [two_mul]
  simp only [dragForce, Finset.mul_sum]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

/-- External forcing is subtracted before summing the change of momentum. -/
theorem drag_momentum (hm : ∀ i, 0 < m i) (hs : ∀ i j, κ i j = κ j i)
    (t : ℝ) (z : Signals I) :
    ∑ i, m i * (dragLaw m κ t z i - (z i).1) = 0 := by
  simp only [drag_balance hm]
  have h := drag_pairing hs z (fun _ => 1)
  simpa using h

theorem drag_work (hm : ∀ i, 0 < m i) (hs : ∀ i j, κ i j = κ j i)
    (t : ℝ) (z : Signals I) :
    ∑ i, (z i).2 * (m i * (dragLaw m κ t z i - (z i).1)) = -dragHeat κ z := by
  simp only [drag_balance hm]
  have h : 2 * (∑ i, (z i).2 * dragForce κ z i) =
      -(∑ i, ∑ j, κ i j * ((z j).2 - (z i).2)^2) := by
    rw [drag_pairing hs z (fun i => (z i).2), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold dragHeat
  linarith only [h]

theorem dragHeat_nonneg (hk : ∀ i j, 0 ≤ κ i j) (z : Signals I) : 0 ≤ dragHeat κ z :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hk i j) (sq_nonneg _)) (by norm_num)

theorem drag_pair_error {a b ε : ℝ} (h : |a - b| ≤ 2 * ε) :
    |a ^ 2 - b ^ 2| ≤ (2 * ε) * (2 * (|b| + ε)) := by
  have hp : |a + b| ≤ 2 * (|b| + ε) := by
    calc
      _ = |(a - b) + (b + b)| := by ring_nf
      _ ≤ |a - b| + (|b| + |b|) := (abs_add_le _ _).trans
        (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ _ := by linarith only [h]
  rw [sq_sub_sq, mul_comm, abs_mul]
  exact mul_le_mul h hp (abs_nonneg _) ((abs_nonneg _).trans h)

/-- A computable bound uses the observed shear of w and a uniform velocity radius. -/
theorem dragHeat_error (hk : ∀ i j, 0 ≤ κ i j) (z w : Signals I) {ε : ℝ}
    (hq : ∀ i, |(z i).2 - (w i).2| ≤ ε) :
    |dragHeat κ z - dragHeat κ w| ≤
      2 * ε * (∑ i, ∑ j, κ i j * (|(w j).2 - (w i).2| + ε)) := by
  unfold dragHeat
  rw [div_sub_div_same, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2), ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hk i j)]
  have h := dist_sub_sub_le (z j).2 (z i).2 (w j).2 (w i).2
  simp only [Real.dist_eq] at h
  have hb := h.trans (add_le_add (hq j) (hq i))
  rw [← two_mul] at hb
  exact (mul_le_mul_of_nonneg_left (drag_pair_error hb) (hk i j)).trans_eq (by ring)

end Drag

section Sampling

variable {I : Type} [Fintype I] {S : I → Set Vec}
  {F : ℝ → Signals I → I → ℝ} {K : ℝ≥0} {t s : ℝ} {z : ℝ → Signals I} {H G : History I}
  {P : I → Set Vec} {ρ δ ε R : ℝ} {y d : ℝ → Signals I} {κ : I → I → ℝ} {m : I → ℝ}

def samples (P : I → Set Vec) (t : ℝ) (z : Signals I) : Signals I :=
  fun i => ((scan (P i) t (z i)).2,(z i).2)

def sampled (P : I → Set Vec) (F : ℝ → Signals I → I → ℝ) (t : ℝ) (z : Signals I) :=
  assemble z (F t (samples P t z))

omit [Fintype I] in
theorem sample_gain (h : ∀ i, Cover (frontier (carrier (S i))) (P i) ρ)
    (ht : t ∈ Window) (w : Signals I) (i : I) :
    dist (samples P t w i) (readings S t w i) ≤ 3/2*ρ := by
  have hs : dist (scan (P i) t (w i)) (drive (carrier (S i)) t (w i)) ≤ 3/2*ρ :=
    scan_bound (h i) ht (w i)
  rw [Prod.dist_eq] at hs ⊢
  exact max_le (max_le_iff.mp hs).2 (max_le_iff.mp hs).1

theorem sample_residual (hρ : 0 ≤ ρ)
    (h : ∀ i, Cover (frontier (carrier (S i))) (P i) ρ)
    (hf : Controller F K) (hy : Approx (sampled P F) 0 1 y d ε) :
    Approx (dynamics S F) 0 1 y d (ε + K*(3/2*ρ)) := by
  apply change_velocity hy
  intro t ht
  have hh := Ico_subset_Icc_self ht
  have hu : dist (samples P t (y t)) (readings S t (y t)) ≤ 3/2*ρ :=
    (dist_pi_le_iff (by positivity)).mpr (sample_gain h hh (y t))
  have hv := ((hf.lip t hh).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left hu K.coe_nonneg)
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Prod.dist_eq]
  refine max_le ?_ ((dist_le_pi_dist _ _ i).trans hv)
  change dist (y t i).2 (y t i).2 ≤ _
  rw [dist_self]
  positivity

/-- Geometry errors only affect the external acceleration. The cost of a
point cloud in the drag law is independent of masses and exchange rates. -/
theorem drag_residual (hρ : 0 ≤ ρ)
    (h : ∀ i, Cover (frontier (carrier (S i))) (P i) ρ)
    (hy : Approx (sampled P (dragLaw m κ)) 0 1 y d ε) :
    Approx (dynamics S (dragLaw m κ)) 0 1 y d (ε + 3/2*ρ) := by
  apply change_velocity hy
  intro t ht
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have hs := sample_gain h (Ico_subset_Icc_self ht) (y t) i
  have he : dragForce κ (samples P t (y t)) i = dragForce κ (readings S t (y t)) i := rfl
  rw [Prod.dist_eq] at hs ⊢
  simp only [sampled,dynamics,assemble,dragLaw,he,dist_add_right]
  exact max_le (max_le_iff.mp hs).2 (max_le_iff.mp hs).1

end Sampling

section Weighted

variable {I : Type} [Fintype I] {m : I → ℝ} {κ : I → I → ℝ} {S : I → Set Vec}
  {x y d : ℝ → Signals I} {t ε : ℝ}

/-- Mass weighted squared shift and speed error. -/
def weighted (m : I → ℝ) (z : Signals I) : ℝ :=
  ∑ i, m i * ((z i).1 ^ 2 + (z i).2 ^ 2)

def weightedRate (m : I → ℝ) (z u : Signals I) : ℝ :=
  ∑ i, m i * (2 * (z i).1 * (u i).1 + 2 * (z i).2 * (u i).2)

theorem weighted_deriv (m : I → ℝ) {u : Signals I}
    (hx : HasDerivWithinAt x u (Ici t) t) :
    HasDerivWithinAt (fun s => weighted m (x s)) (weightedRate m (x t) u) (Ici t) t := by
  unfold weighted weightedRate
  apply HasDerivWithinAt.sum
  intro i _
  have hi := hasDerivWithinAt_pi.mp hx i
  have ha := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hi
  have hq := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hi
  simpa using (((ha.pow 2).add (hq.pow 2)).const_mul (m i))

theorem weighted_cont (m : I → ℝ) (hx : ContinuousOn x Window) :
    ContinuousOn (fun s => weighted m (x s)) Window := by
  unfold weighted
  apply continuousOn_finset_sum
  intro i _
  have hi := continuousOn_pi.mp hx i
  exact continuousOn_const.mul ((hi.fst.pow 2).add (hi.snd.pow 2))

theorem signal_load (S : Set Vec) (ht : t ∈ Window) (z w : ℝ × ℝ) :
    |(drive S t z).2 - (drive S t w).2| ≤ |z.1 - w.1| := by
  have h := (drive_lip S t ht).dist_le_mul z (w.1,z.2)
  rw [NNReal.coe_one,one_mul,Prod.dist_eq,Prod.dist_eq] at h
  simp only [dist_self,max_eq_left dist_nonneg] at h
  rw [← Real.dist_eq,← Real.dist_eq]
  exact (max_le_iff.mp h).2

theorem drag_sub (κ : I → I → ℝ) (S : I → Set Vec) (t : ℝ) (z w : Signals I) (i : I) :
    dragForce κ (readings S t z) i - dragForce κ (readings S t w) i =
      dragForce κ (z - w) i := by
  simp only [dragForce,readings,Pi.sub_apply,Prod.snd_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem weighted_scalar {a q b r s ε : ℝ}
    (hb : |b| ≤ |a|) (hr : |r| ≤ ε) (hs : |s| ≤ ε) :
    2*a*(q+r) + 2*q*(b+s) ≤ 3*(a^2+q^2) + 2*ε^2 := by
  have h₁ : r^2 ≤ ε^2 := sq_le_sq.mpr (hr.trans (le_abs_self _))
  have h₂ : s^2 ≤ ε^2 := sq_le_sq.mpr (hs.trans (le_abs_self _))
  nlinarith only [h₁,h₂,sq_le_sq.mpr hb,sq_nonneg (a-q),sq_nonneg (q-b),
    sq_nonneg (a-r),sq_nonneg (q-s)]

theorem weighted_one (hm : ∀ i, 0 < m i) (ht : t ∈ Window) (z w u : Signals I)
    (hu : dist u (dynamics S (dragLaw m κ) t w) ≤ ε) (i : I) :
    let v := dynamics S (dragLaw m κ) t z - u
    let e := z - w
    m i * (2 * (e i).1 * (v i).1 + 2 * (e i).2 * (v i).2) ≤
      3 * (m i * ((e i).1 ^ 2 + (e i).2 ^ 2)) + 2 * m i * ε ^ 2 +
      2 * ((e i).2 * dragForce κ e i) := by
  let F := fun p => dragLaw m κ t (readings S t p) i
  let L := fun p => (readings S t p i).1
  have hu' := (dist_le_pi_dist u _ i).trans hu
  rw [dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hu'
  have hr : |(w i).2 - (u i).1| ≤ ε := (max_le_iff.mp hu').1
  have hs : |F w - (u i).2| ≤ ε := (max_le_iff.mp hu').2
  have hb : |L z - L w| ≤ |(z i).1 - (w i).1| :=
    signal_load (carrier (S i)) ht (z i) (w i)
  have hl := mul_le_mul_of_nonneg_left (weighted_scalar (q := (z i).2 - (w i).2) hb hr hs) (hm i).le
  have hf : m i * (F z - L z) - m i * (F w - L w) = dragForce κ (z - w) i := by
    unfold F L
    rw [drag_balance hm,drag_balance hm,drag_sub]
  dsimp only
  rw [← hf]
  simp only [Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,dynamics,assemble]
  unfold F at hl ⊢
  linarith only [hl]

theorem weighted_rate (hm : ∀ i, 0 < m i) (hk : ∀ i j, 0 ≤ κ i j)
    (hs : ∀ i j, κ i j = κ j i) (ht : t ∈ Window) (z w u : Signals I)
    (hu : dist u (dynamics S (dragLaw m κ) t w) ≤ ε) :
    weightedRate m (z-w) (dynamics S (dragLaw m κ) t z - u) ≤
      3 * weighted m (z-w) + 2 * (∑ i, m i) * ε ^ 2 := by
  have hh := drag_work hm hs t (z-w)
  simp only [drag_balance hm] at hh
  have hh' : (∑ i, ((z-w) i).2 * dragForce κ (z-w) i) ≤ 0 :=
    hh.trans_le (neg_nonpos.mpr (dragHeat_nonneg hk _))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => weighted_one hm ht z w u hu i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at h
  unfold weighted weightedRate
  exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh'))

/-- The growth rate is independent of the pair coefficients. The residual
must be measured against the complete system, including its drag. -/
theorem weighted_error (hm : ∀ i, 0 < m i) (hk : ∀ i j, 0 ≤ κ i j)
    (hs : ∀ i j, κ i j = κ j i) (hx : Track (dynamics S (dragLaw m κ)) 0 1 x)
    (hy : Approx (dynamics S (dragLaw m κ)) 0 1 y d ε) (ht : t ∈ Window) :
    weighted m (x t - y t) ≤
      gronwallBound (weighted m (x 0 - y 0)) 3 (2 * (∑ i, m i) * ε ^ 2) t := by
  let v := dynamics S (dragLaw m κ)
  let A := fun s => weighted m (x s - y s)
  let D := fun s => weightedRate m (x s - y s) (v s (x s) - d s)
  have hc : ContinuousOn A Window := weighted_cont m ((exact_track hx).cont.sub hy.cont)
  have hd (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : HasDerivWithinAt A (D s) (Ici s) s :=
    weighted_deriv m (((exact_track hx).deriv s hs).sub (hy.deriv s hs))
  have hh (s : ℝ) (ht : s ∈ Ico (0:ℝ) 1) :
      D s ≤ 3 * A s + 2 * (∑ i, m i) * ε ^ 2 :=
    weighted_rate hm hk hs (Ico_subset_Icc_self ht) _ _ _ (hy.residual s ht)
  simpa only [sub_zero] using
    le_gronwallBound_of_liminf_deriv_right_le hc
      (fun s h _ hr => (hd s h).liminf_right_slope_le hr) le_rfl hh t ht

theorem weighted_component (hm : ∀ i, 0 < m i) (z w : Signals I) {R : ℝ}
    (h : weighted m (z-w) ≤ R) (i : I) : dist (z i) (w i) ≤ Real.sqrt (R / m i) := by
  have hi : m i * (((z-w) i).1 ^ 2 + ((z-w) i).2 ^ 2) ≤ R :=
    (Finset.single_le_sum (f := fun j => m j * (((z-w) j).1 ^ 2 + ((z-w) j).2 ^ 2))
      (fun j _ => mul_nonneg (hm j).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (Finset.mem_univ i)).trans h
  have hu := (le_div_iff₀' (hm i)).mpr hi
  simp only [Pi.sub_apply,Prod.fst_sub,Prod.snd_sub] at hu
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply max_le <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs]
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hu
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hu

end Weighted

section WholeSpace

open scoped ENNReal symmDiff
variable {S U : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}
  {b a q h : ℝ → ℝ} {ε η s t : ℝ} {T : ℝ → Vec → Axis → Vec} {d : ℝ → Vec → ℝ} {V : Set Vec} {R L : ℝ} {f g : Vec → Vec}

/-- Squared spatial L² discrepancy of unit-density momenta in the maximum norm.
The zero extension compares both velocities and occupied regions. -/
def discrepancy (U V : Set Vec) (f g : Vec → Vec) :=
  ∫⁻ x, ENNReal.ofReal (dist (U.indicator f x) (V.indicator g x) ^ 2)

theorem discrepancy_bound (hu : MeasurableSet U) (hv : MeasurableSet V)
    (he : ∀ᵐ x ∂volume.restrict U, dist (f x) (g x) ≤ R)
    (hg : ∀ x, ‖g x‖ ≤ L) (hr : 0 ≤ R) :
    discrepancy U V f g ≤ ENNReal.ofReal (R^2) * volume U +
      ENNReal.ofReal ((L+R)^2) * volume (U ∆ V) := by
  rw [← setLIntegral_const, ← setLIntegral_const, ← lintegral_indicator hu,
    ← lintegral_indicator (hu.symmDiff hv), ← lintegral_add_left (measurable_const.indicator hu)]
  apply lintegral_mono_ae
  filter_upwards [(ae_restrict_iff' hu).mp he] with x hx
  by_cases h : x ∈ U
  · rw [indicator_of_mem h]
    by_cases k : x ∈ V
    · rw [indicator_of_mem k,indicator_of_mem h]
      exact le_add_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hx h) 2))
    · have hd := mem_symmDiff.mpr (Or.inl (show x ∈ U ∧ x ∉ V from ⟨h,k⟩))
      rw [indicator_of_not_mem k,indicator_of_mem hd]
      have hl : dist (f x) 0 ≤ L+R := (dist_triangle _ (g x) _).trans
        ((add_le_add (hx h) (by simpa using hg x)).trans_eq (add_comm _ _))
      exact le_add_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg hl 2))
  · rw [indicator_of_not_mem h]
    by_cases k : x ∈ V
    · have hd := mem_symmDiff.mpr (Or.inr (show x ∈ V ∧ x ∉ U from ⟨k,h⟩))
      rw [indicator_of_mem k,indicator_of_mem hd,dist_zero_left]
      exact le_add_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        ((hg x).trans (le_add_of_nonneg_right hr)) 2))
    · simp [indicator_of_not_mem k]

theorem field_norm (q : ℝ → ℝ) (t : ℝ) (x : Vec) : ‖field q t x‖ ≤ 1/2 + |q t| := by
  refine (norm_add_le _ _).trans ?_
  rw [shearVec,norm_smul,unit_transverse,mul_one,norm_smul,unit_axis,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (layer_bound _) le_rfl

def lossBound (S V : Set Vec) (w R : ℝ) :=
  ENNReal.ofReal (R^2) * volume S +
    ENNReal.ofReal ((1/2 + |w| + R)^2) * volume (band V R)

theorem all_space {y : ℝ → ℝ × ℝ} {P : Set Vec} {ρ : ℝ}
    (hw : Relaxed S W v b T d 0) (hp : Primitive b a q) (ht : t ∈ Window)
    (he : Estimate (carrier S) W (field q) a y P t R ρ) :
    let V := flow (fun s => (y s).1) t '' carrier S
    discrepancy (W t) V (v t) (field (fun s => (y s).2) t) ≤ lossBound S V (y t).2 R := by
  intro V
  have hc := (hw.slices t ht).compact
  have hk := start_compact hw
  have hv : IsCompact V := (carrier_compact hk).image (flow _ t).continuous
  have hm : volume (W t) = volume S := by
    rw [← ENNReal.ofReal_toReal (hc.measure_lt_top.ne),← ENNReal.ofReal_toReal (hk.measure_lt_top.ne)]
    exact congrArg ENNReal.ofReal (mass_preserved hw.mass ht)
  have hu : ∀ᵐ x ∂volume.restrict (W t), x ∈ carrier (W t) := by
    rw [Measure.restrict_congr_set (carrier_ae hc.isClosed).symm]
    exact ae_restrict_mem (carrier_closed _).measurableSet
  have hh : volume (W t ∆ V) ≤ volume (band V R) := by
    have hd : W t ∆ V =ᵐ[volume] carrier (W t) ∆ V := by
      filter_upwards [carrier_ae hc.isClosed] with x hx
      change (x ∈ carrier (W t)) = (x ∈ W t) at hx
      change (x ∈ W t ∆ V) = (x ∈ carrier (W t) ∆ V)
      simp only [mem_symmDiff,hx]
    rw [measure_congr hd]
    exact he.2.2.2.2.2
  unfold lossBound
  refine (discrepancy_bound (f := v t) hc.measurableSet hv.measurableSet ?_
    (field_norm _ t) (dist_nonneg.trans (he.1 0))).trans ?_
  · filter_upwards [hu,vanishing hw hp ht] with x hx hy
    rw [hy.1]
    exact he.2.1 x hx
  · rw [hm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh bot_le)

end WholeSpace

section FieldBounds

open Metric
variable {I : Type} [Fintype I] {S : I → Set Vec}
  {F : ℝ → Signals I → I → ℝ} {K : ℝ≥0} {t s : ℝ} {z : ℝ → Signals I} {H G : History I}
  {P : I → Set Vec} {ρ δ ε R : ℝ} {y d : ℝ → Signals I} {κ : I → I → ℝ} {m : I → ℝ}

def CoveredField (S : I → Set Vec) (H : History I) (z y : ℝ → Signals I)
    (P : I → Set Vec) (i : I) (t R ρ : ℝ) :=
  let V := flow (X y i) t '' carrier (S i)
  Estimate (carrier (S i)) (H.region i) (field (Q z i)) (X z i)
    (fun s => y s i) (P i) t R ρ ∧
  (∀ᵐ x ∂volume.restrict (H.region i t), H.velocity i t x = field (Q z i) t x) ∧
  hausdorffDist (frontier (carrier (H.region i t))) (flow (X y i) t '' P i) ≤ R + 3/2*ρ ∧
  discrepancy (H.region i t) V (H.velocity i t) (field (Q y i) t) ≤
    lossBound (S i) V (Q y i t) R

theorem from_state (hu : Interacting S F H) (hz : Reduction S F H z)
    (h : ∀ i, Cover (frontier (carrier (S i))) (P i) ρ) (ht : t ∈ Window) (i : I)
    (he : dist (z t i) (y t i) ≤ R) : CoveredField S H z y P i t R ρ := by
  have hh := hu.weak i
  have hp := hz.prim i
  have hr : Represents (S i) (H.region i) (field (Q z i)) (X z i) (Q z i) :=
    fun _ hs => identify (canonical hh hp) hp hs
  have hb := estimate (y := fun s => y s i) hr (h i) ht he
  exact ⟨hb,(vanishing hh hp ht).mono (fun _ hx => hx.1),cloud_front hr (h i) ht hb,
    all_space hh hp ht hb⟩

def feedbackRadius (K : ℝ≥0) (δ ε ρ t : ℝ) :=
  gronwallBound δ (max 1 K : ℝ≥0) (ε + K*(3/2*ρ)) t

theorem feedback_certificate (hu : Interacting S F H) (hm : ∀ i, 0 < volume.real (S i))
    (hf : Controller F K) (hρ : 0 ≤ ρ)
    (h : ∀ i, Cover (frontier (carrier (S i))) (P i) ρ)
    (hy : Approx (sampled P F) 0 1 y d ε) (hd : dist 0 (y 0) ≤ δ) :
    ∃ z, Reduction S F H z ∧ ∀ t ∈ Window, ∀ i,
      CoveredField S H z y P i t (feedbackRadius K δ ε ρ t) ρ := by
  obtain ⟨w,hw⟩ := reduce_system hu hm
  refine ⟨w,hw,fun t ht i => from_state hu hw h ht i ?_⟩
  have he := EvolveMotion.error (dynamics_lip S hf) hw.path (sample_residual hρ h hf hy)
    (show dist (w 0) (y 0) ≤ δ by rwa [hw.start]) ht
  rw [sub_zero] at he
  exact (dist_le_pi_dist _ _ i).trans he

end FieldBounds

section DragBound

variable {I : Type} [Fintype I] {S : I → Set Vec}
  {F : ℝ → Signals I → I → ℝ} {K : ℝ≥0} {t s : ℝ} {z : ℝ → Signals I} {H G : History I}
  {P : I → Set Vec} {ρ δ ε R : ℝ} {y d : ℝ → Signals I} {κ : I → I → ℝ} {m : I → ℝ}

def masses (S : I → Set Vec) := fun i => volume.real (S i)

def dragRadius (m : I → ℝ) (w : Signals I) (ε ρ t : ℝ) (i : I) :=
  Real.sqrt (gronwallBound (weighted m (0 - w)) 3
    (2 * (∑ j, m j) * (ε+3/2*ρ)^2) t / m i)

theorem drag_certificate (hu : Interacting S (dragLaw (masses S) κ) H)
    (hm : ∀ i, 0 < volume.real (S i)) (hk : ∀ i j, 0 ≤ κ i j)
    (hs : ∀ i j, κ i j = κ j i) (hρ : 0 ≤ ρ)
    (h : ∀ i, Cover (frontier (carrier (S i))) (P i) ρ)
    (hy : Approx (sampled P (dragLaw (masses S) κ)) 0 1 y d ε) :
    ∃ z, Reduction S (dragLaw (masses S) κ) H z ∧ ∀ t ∈ Window,
      let r := dragRadius (masses S) (y 0) ε ρ t
      (∀ i, CoveredField S H z y P i t (r i) ρ) ∧
      |dragHeat κ (observed S H t) - dragHeat κ (y t)| ≤
        2 * ‖r‖ * (∑ i, ∑ j, κ i j * (|(y t j).2 - (y t i).2| + ‖r‖)) := by
  obtain ⟨w,hw⟩ := reduce_system hu hm
  refine ⟨w,hw,?_⟩
  intro t ht r
  have he := weighted_error (m := masses S) hm hk hs hw.path (drag_residual hρ h hy) ht
  rw [hw.start] at he
  have hh (i : I) : dist (w t i) (y t i) ≤ r i := weighted_component hm _ _ he i
  refine ⟨fun i => from_state hu hw h ht i (hh i),dragHeat_error hk _ _ ?_⟩
  intro i
  rw [hw.obs t ht,← Real.dist_eq]
  have hi := hh i
  rw [Prod.dist_eq] at hi
  exact (max_le_iff.mp hi).2.trans ((le_abs_self _).trans (norm_le_pi_norm r i))

end DragBound

section MechanicalBalance

variable {I : Type} [Fintype I] {S : I → Set Vec}
  {F : ℝ → Signals I → I → ℝ} {K : ℝ≥0} {t s : ℝ} {z : ℝ → Signals I} {H G : History I}
  {P : I → Set Vec} {ρ δ ε R : ℝ} {y d : ℝ → Signals I} {κ : I → I → ℝ} {m : I → ℝ}

def forcingPower (m : I → ℝ) (w : Signals I) :=
  ∑ i, (w i).2 * (m i * (w i).1)

def changeInEnergy (S : I → Set Vec) (H : History I) (s : ℝ) :=
  ∑ i, ((∫ x in H.region i s, Equations.kinetic (H.velocity i s x)) -
    ∫ p in S i, Equations.kinetic (shearVec p))

omit [Fintype I] in
theorem phase_power (hu : Interacting S F H) (hm : ∀ i, 0 < volume.real (S i))
    (ht : t ∈ Window) (i : I) :
    (∫ x in H.region i t, H.accel i t * H.velocity i t x 0) =
      (observed S H t i).2 * (masses S i * F t (observed S H t) i) := by
  rw [integral_const_mul,hu.law t ht i]
  simp only [observed,masses]
  field_simp [(hm i).ne']
  ring

theorem net_power (hu : Interacting S (dragLaw (masses S) κ) H)
    (hm : ∀ i, 0 < volume.real (S i)) (hs : ∀ i j, κ i j = κ j i) (ht : t ∈ Window) :
    (∑ i, ∫ x in H.region i t, H.accel i t * H.velocity i t x 0) =
      forcingPower (masses S) (observed S H t) - dragHeat κ (observed S H t) := by
  simp only [phase_power hu hm ht]
  have he := drag_work (m := masses S) hm hs t (observed S H t)
  simp only [mul_sub,Finset.sum_sub_distrib] at he
  unfold forcingPower
  exact (sub_eq_iff_eq_add.mp he).trans (by rw [add_comm,sub_eq_add_neg])

omit [Fintype I] in
theorem phase_energy (hu : Interacting S F H) (hs : s ∈ Window) (i : I) :
    (∫ x in H.region i s, Equations.kinetic (H.velocity i s x)) -
      (∫ p in S i, Equations.kinetic (shearVec p)) =
        ∫ t in Ioc 0 s, ∫ x in H.region i t, H.accel i t * H.velocity i t x 0 := by
  have hw := hu.weak i
  obtain ⟨a,q,hp⟩ := primitives hw.force
  have he : (∫ x in H.region i s, Equations.kinetic (H.velocity i s x)) =
      ∫ x in H.region i s, Equations.kinetic (field q s x) := by
    apply integral_congr_ae
    filter_upwards [vanishing hw hp hs] with x hx
    rw [hx.1]
  rw [he,(global_energy (canonical hw hp) hs).2]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  apply integral_congr_ae
  filter_upwards [vanishing hw hp ⟨ht.1.le,ht.2.trans hs.2⟩] with x hx
  rw [hx.1]

/-- A single balance for the kinetic energy of all the occupied regions,
external work, and the energy lost to pairwise drag. -/
theorem energy_ledger (hu : Interacting S (dragLaw (masses S) κ) H)
    (hm : ∀ i, 0 < volume.real (S i)) (hs : ∀ i j, κ i j = κ j i) (ht : t ∈ Window) :
    changeInEnergy S H t + (∫ u in Ioc 0 t, dragHeat κ (observed S H u)) =
      ∫ u in Ioc 0 t, forcingPower (masses S) (observed S H u) := by
  obtain ⟨w,hw⟩ := reduce_system hu hm
  have hc : ContinuousOn (observed S H) Window :=
    (readings_cont S (exact_track hw.path).cont).congr hw.obs
  have hi (i : I) := continuousOn_pi.mp hc i
  have hd : ContinuousOn (fun u => dragHeat κ (observed S H u)) Window := by
    unfold dragHeat
    refine ContinuousOn.div_const (continuousOn_finset_sum _ ?_) _
    intro i _
    refine continuousOn_finset_sum _ ?_
    intro j _
    exact continuousOn_const.mul (((hi j).snd.sub (hi i).snd).pow 2)
  have hf : ContinuousOn (fun u => forcingPower (masses S) (observed S H u)) Window := by
    unfold forcingPower
    refine continuousOn_finset_sum _ ?_
    intro i _
    exact (hi i).snd.mul (continuousOn_const.mul (hi i).fst)
  have hsub : Ioc (0:ℝ) t ⊆ Window := fun _ hx => ⟨hx.1.le,hx.2.trans ht.2⟩
  rw [← eq_sub_iff_add_eq, ← integral_sub
    ((hf.integrableOn_compact isCompact_Icc).mono_set hsub)
    ((hd.integrableOn_compact isCompact_Icc).mono_set hsub)]
  unfold changeInEnergy
  simp only [phase_energy hu ht]
  rw [← integral_finset_sum _ (fun i _ => ((hu.weak i).energy t ht).1)]
  exact setIntegral_congr_fun measurableSet_Ioc (fun _ hu' => net_power hu hm hs (hsub hu'))

end MechanicalBalance

section FiniteCloud

open Metric
open scoped ENNReal
variable {S U : Set Vec} {W : ℝ → Set Vec} {v : ℝ → Vec → Vec}
  {b a q h : ℝ → ℝ} {ε η s t : ℝ} {T : ℝ → Vec → Axis → Vec} {d : ℝ → Vec → ℝ} {P : Finset Vec} {ρ R : ℝ}

theorem cube_cover (h : Cover (frontier (carrier S)) P ρ)
    (ht : t ∈ Window) (a : ℝ → ℝ) (R : ℝ) :
    band (flow a t '' carrier S) R ⊆
      ⋃ p ∈ P, closedBall (flow a t p) (R + 3/2*ρ) := by
  intro x hx
  obtain ⟨u,hu,hd⟩ := hx
  rw [← Homeomorph.image_frontier] at hu
  obtain ⟨p,hp,rfl⟩ := hu
  obtain ⟨z,hz,hc⟩ := h.left p hp
  refine mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hz,?_⟩⟩
  have hl := flow_space ht (a t,0) p z
  have he : ⇑(place (encode t (a t,0))) = flow a t := placement a 0 t
  rw [he] at hl
  exact (dist_triangle x (flow a t p) _).trans
    (add_le_add hd (hl.trans (mul_le_mul_of_nonneg_left hc (by norm_num))))

theorem cube_volume (h : Cover (frontier (carrier S)) P ρ)
    (ht : t ∈ Window) (a : ℝ → ℝ) (hr : 0 ≤ R) :
    volume (band (flow a t '' carrier S) R) ≤
      P.card * ENNReal.ofReal ((2*(R+3/2*ρ))^3) := by
  have hh := h.nonneg
  have hv := measure_biUnion_finset_le (μ := volume) P
    (fun p => closedBall (flow a t p) (R + 3/2*ρ))
  refine (measure_mono (cube_cover h ht a R)).trans (hv.trans ?_)
  simp only [Real.volume_pi_closedBall _ (show 0 ≤ R+3/2*ρ by positivity),Axis,
    Fintype.card_fin,Finset.sum_const,nsmul_eq_mul,le_refl]

theorem finite_loss (h : Cover (frontier (carrier S)) P ρ)
    (ht : t ∈ Window) (a : ℝ → ℝ) (hr : 0 ≤ R) (w : ℝ) :
    lossBound S (flow a t '' carrier S) w R ≤ ENNReal.ofReal (R^2) * volume S +
      ENNReal.ofReal ((1/2 + |w| + R)^2) * (P.card * ENNReal.ofReal ((2*(R+3/2*ρ))^3)) :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (cube_volume h ht a hr) bot_le)

end FiniteCloud

end Kasumi.Evolve.Feedback.Euler
end

#print axioms Kasumi.Evolve.Feedback.Euler.momentTest_smooth
#print axioms Kasumi.Evolve.Feedback.Euler.momentTest_flux
#print axioms Kasumi.Evolve.Feedback.Euler.moment_identity
#print axioms Kasumi.Evolve.Feedback.Euler.mass_of_kinetic
#print axioms Kasumi.Evolve.Feedback.Euler.momentum_of_kinetic
#print axioms Kasumi.Evolve.Feedback.Euler.local_energy
#print axioms Kasumi.Evolve.Feedback.Euler.global_energy
#print axioms Kasumi.Evolve.Feedback.Euler.euler_of_kinetic
#print axioms Kasumi.Evolve.Feedback.Euler.smooth_layer
#print axioms Kasumi.Evolve.Feedback.Euler.layer_chart
#print axioms Kasumi.Evolve.Feedback.Euler.slab_inclusion
#print axioms Kasumi.Evolve.Feedback.Euler.slab_smooth
#print axioms Kasumi.Evolve.Feedback.Euler.slab_constant
#print axioms Kasumi.Evolve.Feedback.Euler.slab_rate
#print axioms Kasumi.Evolve.Feedback.Euler.transported_slab
#print axioms Kasumi.Evolve.Feedback.Euler.transport_support
#print axioms Kasumi.Evolve.Feedback.Euler.moments_zero
#print axioms Kasumi.Evolve.Feedback.Euler.relax
#print axioms Kasumi.Evolve.Feedback.Euler.start_compact
#print axioms Kasumi.Evolve.Feedback.Euler.layer_bound
#print axioms Kasumi.Evolve.Feedback.Euler.profile_bound
#print axioms Kasumi.Evolve.Feedback.Euler.axial_c1
#print axioms Kasumi.Evolve.Feedback.Euler.lateral_c1
#print axioms Kasumi.Evolve.Feedback.Euler.energyTest_c1
#print axioms Kasumi.Evolve.Feedback.Euler.axial_rate
#print axioms Kasumi.Evolve.Feedback.Euler.lateral_rate
#print axioms Kasumi.Evolve.Feedback.Euler.energyTest_rate
#print axioms Kasumi.Evolve.Feedback.Euler.rel_eq
#print axioms Kasumi.Evolve.Feedback.Euler.rel_nonneg
#print axioms Kasumi.Evolve.Feedback.Euler.kinetic_int
#print axioms Kasumi.Evolve.Feedback.Euler.h_int
#print axioms Kasumi.Evolve.Feedback.Euler.slice_int
#print axioms Kasumi.Evolve.Feedback.Euler.rel_int
#print axioms Kasumi.Evolve.Feedback.Euler.integral_four
#print axioms Kasumi.Evolve.Feedback.Euler.rel_expand
#print axioms Kasumi.Evolve.Feedback.Euler.coupling_bound
#print axioms Kasumi.Evolve.Feedback.Euler.cancellation
#print axioms Kasumi.Evolve.Feedback.Euler.rates
#print axioms Kasumi.Evolve.Feedback.Euler.exchange_formula
#print axioms Kasumi.Evolve.Feedback.Euler.exchange_le
#print axioms Kasumi.Evolve.Feedback.Euler.relative_budget
#print axioms Kasumi.Evolve.Feedback.Euler.absorb
#print axioms Kasumi.Evolve.Feedback.Euler.seed_bound
#print axioms Kasumi.Evolve.Feedback.Euler.smooth_estimate
#print axioms Kasumi.Evolve.Feedback.Euler.layer_cont
#print axioms Kasumi.Evolve.Feedback.Euler.compare_layers
#print axioms Kasumi.Evolve.Feedback.Euler.transfer_estimate
#print axioms Kasumi.Evolve.Feedback.Euler.arbitrary_scale
#print axioms Kasumi.Evolve.Feedback.Euler.stability
#print axioms Kasumi.Evolve.Feedback.Euler.relative_form
#print axioms Kasumi.Evolve.Feedback.Euler.kinetic_separates
#print axioms Kasumi.Evolve.Feedback.Euler.vanishing
#print axioms Kasumi.Evolve.Feedback.Euler.mass_congr
#print axioms Kasumi.Evolve.Feedback.Euler.canonical
#print axioms Kasumi.Evolve.Feedback.Euler.carrier_eq
#print axioms Kasumi.Evolve.Feedback.Euler.kinetic_iff
#print axioms Kasumi.Evolve.Feedback.Euler.energy_equality
#print axioms Kasumi.Evolve.Feedback.Euler.mass_preserved
#print axioms Kasumi.Evolve.Feedback.Euler.measured
#print axioms Kasumi.Evolve.Feedback.Euler.raw_family
#print axioms Kasumi.Evolve.Feedback.Euler.readings_lip
#print axioms Kasumi.Evolve.Feedback.Euler.dynamics_lip
#print axioms Kasumi.Evolve.Feedback.Euler.readings_cont
#print axioms Kasumi.Evolve.Feedback.Euler.evaluated_cont
#print axioms Kasumi.Evolve.Feedback.Euler.dynamics_time
#print axioms Kasumi.Evolve.Feedback.Euler.phases
#print axioms Kasumi.Evolve.Feedback.Euler.reduce_system
#print axioms Kasumi.Evolve.Feedback.Euler.lift_weak
#print axioms Kasumi.Evolve.Feedback.Euler.close_law
#print axioms Kasumi.Evolve.Feedback.Euler.interacting_exists
#print axioms Kasumi.Evolve.Feedback.Euler.interacting_unique
#print axioms Kasumi.Evolve.Feedback.Euler.wellposed
#print axioms Kasumi.Evolve.Feedback.Euler.dragForce_error
#print axioms Kasumi.Evolve.Feedback.Euler.drag_controller
#print axioms Kasumi.Evolve.Feedback.Euler.drag_balance
#print axioms Kasumi.Evolve.Feedback.Euler.drag_pairing
#print axioms Kasumi.Evolve.Feedback.Euler.drag_momentum
#print axioms Kasumi.Evolve.Feedback.Euler.drag_work
#print axioms Kasumi.Evolve.Feedback.Euler.dragHeat_nonneg
#print axioms Kasumi.Evolve.Feedback.Euler.drag_pair_error
#print axioms Kasumi.Evolve.Feedback.Euler.dragHeat_error
#print axioms Kasumi.Evolve.Feedback.Euler.sample_gain
#print axioms Kasumi.Evolve.Feedback.Euler.sample_residual
#print axioms Kasumi.Evolve.Feedback.Euler.drag_residual
#print axioms Kasumi.Evolve.Feedback.Euler.weighted_deriv
#print axioms Kasumi.Evolve.Feedback.Euler.weighted_cont
#print axioms Kasumi.Evolve.Feedback.Euler.signal_load
#print axioms Kasumi.Evolve.Feedback.Euler.drag_sub
#print axioms Kasumi.Evolve.Feedback.Euler.weighted_scalar
#print axioms Kasumi.Evolve.Feedback.Euler.weighted_one
#print axioms Kasumi.Evolve.Feedback.Euler.weighted_rate
#print axioms Kasumi.Evolve.Feedback.Euler.weighted_error
#print axioms Kasumi.Evolve.Feedback.Euler.weighted_component
#print axioms Kasumi.Evolve.Feedback.Euler.discrepancy_bound
#print axioms Kasumi.Evolve.Feedback.Euler.field_norm
#print axioms Kasumi.Evolve.Feedback.Euler.all_space
#print axioms Kasumi.Evolve.Feedback.Euler.from_state
#print axioms Kasumi.Evolve.Feedback.Euler.feedback_certificate
#print axioms Kasumi.Evolve.Feedback.Euler.drag_certificate
#print axioms Kasumi.Evolve.Feedback.Euler.phase_power
#print axioms Kasumi.Evolve.Feedback.Euler.net_power
#print axioms Kasumi.Evolve.Feedback.Euler.phase_energy
#print axioms Kasumi.Evolve.Feedback.Euler.energy_ledger
#print axioms Kasumi.Evolve.Feedback.Euler.cube_cover
#print axioms Kasumi.Evolve.Feedback.Euler.cube_volume
#print axioms Kasumi.Evolve.Feedback.Euler.finite_loss
