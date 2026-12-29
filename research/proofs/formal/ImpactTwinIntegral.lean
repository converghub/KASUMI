import ImpactTwinConvex

/-! Weighted spatial integrals of the difference of measured densities
over the entire common window, at any positive recorded time and any
fixed transverse coordinates. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film Wedge Set MeasureTheory

def massSignal (C D : Capture) (j i : Bool) (t y z x : ℝ) :=
  let p : X := ![t,x,y,z]
  (sample C j i p).ρ p - (sample D j i p).ρ p

def detector (d : Setup) {S T : Stack} (u : Window S) (v : Window T) (j i : Bool)
    (t y z : ℝ) (f : ℝ → ℝ) :=
  ∫ x in u.left..u.right, f x * massSignal (record d u) (record d v) j i t y z x

variable {d : Setup} {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {t l r : ℝ} {f : ℝ → ℝ}

theorem restrict_weights {g : ℝ → ℝ} {L R : ℝ}
    (h₁ : L ≤ l) (h₂ : l ≤ r) (h₃ : r ≤ R) (h : ∀ x ∉ Ioc l r, g x = 0) :
    (∫ x in L..R, g x) = ∫ x in l..r, g x := by
  rw [intervalIntegral.integral_of_le ((h₁.trans h₂).trans h₃),
    intervalIntegral.integral_of_le h₂,setIntegral_eq_integral_of_forall_compl_eq_zero h,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (show ∀ x ∉ Ioc L R, g x = 0 from fun x hx => h x (fun k => hx (Ioc_subset_Ioc h₁ h₃ k)))]

theorem rescale_weight (ht : 0 < t) :
    MapsTo (fun s => s*t) (Icc l r) (Icc (l*t) (r*t)) :=
  fun _ h => ⟨mul_le_mul_of_nonneg_right h.1 ht.le,mul_le_mul_of_nonneg_right h.2 ht.le⟩

theorem rescale_convex (ht : 0 < t) (hf : StrictConvexOn ℝ (Icc (l*t) (r*t)) f) :
    StrictConvexOn ℝ (Icc l r) (fun s => f (s*t)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy hxy a b ha hb h
  have h' := hf.2 (rescale_weight ht hx) (rescale_weight ht hy)
    (mt (mul_right_cancel₀ ht.ne') hxy) ha hb h
  simpa only [smul_eq_mul,add_mul,mul_assoc] using h'

namespace PairedFilm

variable (q : PairedFilm d o a b u v)
include q

theorem recorded_segment (ht : 0 < t) (he : t ≤ u.finish) :
    u.left ≤ firstRay T * t ∧ firstRay T * t < S.water.v * t ∧ S.water.v * t ≤ u.right := by
  have h := v.reflected q.twin.released.2.ne le_rfl le_rfl t
    ⟨ht.le,he.trans_eq q.shared.finish⟩
  have k := contact_bound u q.first.oriented ht.le he
  simp only [path_pos,still_pos,zero_add,sub_zero] at h k
  rw [q.shared.left]
  exact ⟨h,mul_lt_mul_of_pos_right ((ray_order T).trans_lt q.twin.nested.2.2.2) ht,k⟩

theorem signal_on (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ)
    {x : ℝ} (hx : x ≤ S.water.v*t) :
    massSignal (record d u) (record d v) j i t y z x =
      massDensity S (x/t) - massDensity T (x/t) := by
  let p : X := ![t,x,y,z]
  have hx' : x/t ≤ S.water.v := (div_le_iff₀ ht).mpr hx
  have hy : x/t ≤ T.water.v := by rw [←q.twin.common.water]; exact hx'
  have hs : p 1 = (x/t) * p 0 := (div_mul_cancel₀ x ht.ne').symm
  have hv := (ray_sample d u j i q.twin.released.1 (z := p) ht he hs hx').2
  have hu := (ray_sample d v j i q.twin.released.2 (z := p) ht (he.trans_eq q.shared.finish) hs hy).2
  exact congrArg₂ (· - ·) hv hu

theorem signal_off (j i : Bool) (he : t ≤ u.finish) (y z : ℝ) {x : ℝ}
    (hx : x ∉ Ioc (firstRay T*t) (S.water.v*t)) :
    massSignal (record d u) (record d v) j i t y z x = 0 := by
  let p : X := ![t,x,y,z]
  have hp : ¬ changed S T p := fun h => hx h.2
  have h := q.twin.outside q.shared d j i (z := p) he hp
  exact sub_eq_zero.mpr (congrArg (fun B => B.ρ p) h)

theorem detector_integrable (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ)
    (hc : ContinuousOn f (Icc (firstRay T*t) (S.water.v*t))) :
    Integrable (fun x => f x * massSignal (record d u) (record d v) j i t y z x) volume := by
  let P := fun x => f x * (massDensity S (x/t) - massDensity T (x/t))
  have ha := (mass_continuous q.twin.released.1).sub (mass_continuous q.twin.released.2)
  have hp : ContinuousOn P (Icc (firstRay T*t) (S.water.v*t)) :=
    hc.mul (ha.comp (continuous_id.div_const t)).continuousOn
  have h : (fun x => f x * massSignal (record d u) (record d v) j i t y z x) =
      (Ioc (firstRay T*t) (S.water.v*t)).indicator P := by
    funext x
    by_cases h : x ∈ Ioc (firstRay T*t) (S.water.v*t)
    · rw [indicator_of_mem h,q.signal_on j i ht he y z h.2]
    rw [indicator_of_not_mem h,q.signal_off j i he y z h,mul_zero]
  rw [h,integrable_indicator_iff measurableSet_Ioc]
  exact hp.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem detector_formula (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ)
    (hc : ContinuousOn f (Icc (firstRay T*t) (S.water.v*t))) :
    detector d u v j i t y z f = t * ((∫ s in firstRay T..S.water.v, f (s*t) * massDensity S s)
      - (∫ s in firstRay T..S.water.v, f (s*t) * massDensity T s)) := by
  have hw : firstRay T ≤ S.water.v := (ray_order T).trans q.twin.nested.2.2.2.le
  obtain ⟨h₁,h₂,h₃⟩ := q.recorded_segment ht he
  have hf : ContinuousOn (fun s => f (s*t)) (Icc (firstRay T) S.water.v) :=
    hc.comp (continuous_id.mul continuous_const).continuousOn (rescale_weight ht)
  have hi := (hf.mul (mass_continuous q.twin.released.1).continuousOn).intervalIntegrable_of_Icc
    (μ := volume) hw
  have hk := (hf.mul (mass_continuous q.twin.released.2).continuousOn).intervalIntegrable_of_Icc
    (μ := volume) hw
  let G := fun s => f (s*t) * massDensity S s - f (s*t) * massDensity T s
  have H : (∫ x in firstRay T*t..S.water.v*t, G (x/t)) = t * ∫ s in firstRay T..S.water.v, G s := by
    rw [intervalIntegral.integral_comp_div G ht.ne',smul_eq_mul,
      mul_div_cancel_right₀ _ ht.ne',mul_div_cancel_right₀ _ ht.ne']
  rw [detector,←intervalIntegral.integral_sub hi hk,←H]
  have hz (x : ℝ) (hx : x ∉ Ioc (firstRay T*t) (S.water.v*t)) :
      f x * massSignal (record d u) (record d v) j i t y z x = 0 := by
    rw [q.signal_off j i he y z hx,mul_zero]
  rw [restrict_weights h₁ h₂.le h₃ hz]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le h₂.le] at hx
  dsimp only [G]
  rw [q.signal_on j i ht he y z hx.2,div_mul_cancel₀ _ ht.ne',mul_sub]

theorem affine_zero (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z α β : ℝ) :
    detector d u v j i t y z (fun x => α + β*x) = 0 := by
  have hf : Continuous (fun x => α+β*x) := by fun_prop
  rw [q.detector_formula j i ht he y z hf.continuousOn]
  simp only [show ∀ s : ℝ, β*(s*t) = β*t*s by intro s; ring]
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (q.twin.affine_mass α (β*t)))

theorem convex_positive (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ)
    (hf : StrictConvexOn ℝ (Icc (firstRay T*t) (S.water.v*t)) f)
    (hc : ContinuousOn f (Icc (firstRay T*t) (S.water.v*t))) :
    0 < detector d u v j i t y z f := by
  rw [q.detector_formula j i ht he y z hc]
  exact mul_pos ht (sub_pos.mpr (q.twin.convex_mass (rescale_convex ht hf)
    (hc.comp (continuous_id.mul continuous_const).continuousOn (rescale_weight ht))))

end PairedFilm

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.restrict_weights
#print axioms Kasumi.Impact.Echo.rescale_weight
#print axioms Kasumi.Impact.Echo.rescale_convex
#print axioms Kasumi.Impact.Echo.PairedFilm.recorded_segment
#print axioms Kasumi.Impact.Echo.PairedFilm.signal_on
#print axioms Kasumi.Impact.Echo.PairedFilm.signal_off
#print axioms Kasumi.Impact.Echo.PairedFilm.detector_integrable
#print axioms Kasumi.Impact.Echo.PairedFilm.detector_formula
#print axioms Kasumi.Impact.Echo.PairedFilm.affine_zero
#print axioms Kasumi.Impact.Echo.PairedFilm.convex_positive
