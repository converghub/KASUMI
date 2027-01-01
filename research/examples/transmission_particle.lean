import transmission_map

/-! Particle velocity and stretch are those of the actual states on
each moving region. Away from the fronts they are classical derivatives
of one and the same placement. -/
noncomputable section
namespace Kasumi.Transmission
open Filter
open scoped Topology

def atLabel (t x : ℝ) (l : Trace) : List Front → Trace
  | [] => l
  | f :: fs => if point f t < x then atLabel t x f.r fs else l

theorem stationary_ramp {t x z : ℝ} {fs : List Front} (ho : ordered t z fs)
    (hx : x < z) :
    (fun y : ℝ × ℝ => weighted stretch (ramp y.2) fs y.1) =ᶠ[𝓝 (t,x)] fun _ => 0 := by
  induction fs generalizing z with
  | nil => exact EventuallyEq.rfl
  | cons f fs ih =>
    rw [ordered] at ho
    have hn := hx.trans_le ho.1
    have hc : Continuous (fun y : ℝ × ℝ => point f y.1) := by unfold point; fun_prop
    have h := (isOpen_lt continuous_snd hc).mem_nhds (x := (t,x)) hn
    filter_upwards [h,ih ho.2 hn] with y hy hh
    change y.2 < point f y.1 at hy
    change (stretch f.r - stretch f.l) * ramp y.2 (point f y.1) +
      weighted stretch (ramp y.2) fs y.1 = 0
    rw [show weighted stretch (ramp y.2) fs y.1 = 0 from hh,ramp,
      max_eq_right (sub_nonpos.mpr hy.le),mul_zero,add_zero]

theorem local_affine {t x z : ℝ} {l r : Trace} {fs : List Front}
    (hc : joined l r fs) (ho : ordered t z fs)
    (hf : ∀ f ∈ fs, Fits f) (hx : ∀ f ∈ fs, point f t ≠ x) :
    let a := atLabel t x l fs
    ∃ c : ℝ, ∀ᶠ y : ℝ × ℝ in 𝓝 (t,x),
      place l fs y.1 y.2 = stretch a*y.2 + a.u*y.1 + c := by
  induction fs generalizing l z with
  | nil => exact ⟨0,Eventually.of_forall fun _ => rfl⟩
  | cons f fs ih =>
    rw [joined] at hc
    rw [ordered] at ho
    obtain ⟨he,hj⟩ := hc
    subst l
    rcases lt_or_gt_of_ne (hx f List.mem_cons_self) with ha|ha
    · obtain ⟨c,h⟩ := ih hj ho.2 (fun _ h => hf _ (List.mem_cons_of_mem _ h))
        (fun _ h => hx _ (List.mem_cons_of_mem _ h))
      have hk := (hf f List.mem_cons_self).kin
      have hp : Continuous (fun y : ℝ × ℝ => point f y.1) := by unfold point; fun_prop
      have hh := (isOpen_lt hp continuous_snd).mem_nhds (x := (t,x)) ha
      refine ⟨c-(stretch f.r - stretch f.l)*f.origin,?_⟩
      filter_upwards [hh,h] with y hy hy'
      change point f y.1 < y.2 at hy
      simp only [atLabel,if_pos ha]
      change stretch f.l*y.2 + f.l.u*y.1 +
        ((stretch f.r - stretch f.l)*ramp y.2 (point f y.1) +
          weighted stretch (ramp y.2) fs y.1) = _
      rw [ramp,max_eq_left (sub_nonneg.mpr hy.le),point]
      unfold place at hy'
      linear_combination hy' + y.1 * hk
    · refine ⟨0,?_⟩
      filter_upwards [stationary_ramp (show ordered t (point f t) (f::fs) from
        ⟨le_rfl,ho.2⟩) ha] with y hy
      simp only [atLabel,if_neg (not_lt_of_ge ha.le),place,
        show weighted stretch (ramp y.2) (f::fs) y.1 = 0 from hy]

theorem actual_motion {t x z : ℝ} {l r : Trace} {fs : List Front}
    (hc : joined l r fs) (ho : ordered t z fs)
    (hf : ∀ f ∈ fs, Fits f) (hx : ∀ f ∈ fs, point f t ≠ x) :
    HasDerivAt (fun τ => place l fs τ x) (atLabel t x l fs).u t ∧
    HasDerivAt (place l fs t) (stretch (atLabel t x l fs)) x := by
  let a := atLabel t x l fs
  obtain ⟨c,h⟩ := local_affine hc ho hf hx
  have ht : Tendsto (fun τ : ℝ => (τ,x)) (𝓝 t) (𝓝 (t,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : Tendsto (fun y : ℝ => (t,y)) (𝓝 x) (𝓝 (t,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  constructor
  · have hh : HasDerivAt (fun τ => stretch a*x + a.u*τ + c) a.u t := by
      simpa only [mul_one] using ((((hasDerivAt_id' t).const_mul a.u).const_add
        (stretch a*x)).add_const c)
    exact hh.congr_of_eventuallyEq (ht.eventually h)
  · have hh : HasDerivAt (fun y => stretch a*y + a.u*t + c) (stretch a) x := by
      simpa only [mul_one] using ((((hasDerivAt_id' x).const_mul (stretch a)).add_const
        (a.u*t)).add_const c)
    exact hh.congr_of_eventuallyEq (he.eventually h)

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.stationary_ramp
#print axioms Kasumi.Transmission.local_affine
#print axioms Kasumi.Transmission.actual_motion
