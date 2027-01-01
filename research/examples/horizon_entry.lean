import horizon_start

/-! Entry into an arbitrary label set after contact. A local space-time
inverse tracks the label of a stationary spatial point. The curve's
first derivative controls the remainder inside an inward ball. -/
noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled Set Filter
open scoped Topology

def sweepPos (m : Motion) (q : ℝ × Vec) := (q.1,m.pos q.1 q.2)

variable {m : Motion} {a : ℝ} {x u : Vec} {S : Set Vec}

theorem entry_curve {X : ℝ → Vec} (hX : HasDerivAt X (-u) a) (hx : X a = x)
    (hi : ∀ᶠ s in 𝓝[>] a, Metric.ball (x - (s-a) • u) ((s-a)*‖u‖) ⊆ S)
    (hu : u ≠ 0) : ∀ᶠ s in 𝓝[>] a, X s ∈ interior S := by
  have hn := norm_pos_iff.mpr hu
  have he := (hasDerivAt_iff_isLittleO.mp hX).def (half_pos hn)
  filter_upwards [hi,eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds he] with s hs ht hr
  apply interior_maximal hs Metric.isOpen_ball
  have hd : 0 < s-a := sub_pos.mpr ht
  rw [Metric.mem_ball,dist_eq_norm]
  rw [hx,smul_neg,sub_neg_eq_add,Real.norm_eq_abs,abs_of_pos hd] at hr
  rw [show X s - (x - (s-a) • u) = X s - x + (s-a) • u by abel]
  exact hr.trans_lt ((mul_lt_mul_of_pos_right (half_lt_self hn) hd).trans_eq (mul_comm _ _))

theorem entry_image {e : PartialHomeomorph (ℝ × Vec) (ℝ × Vec)}
    (he : (e : (ℝ × Vec) → ℝ × Vec) = sweepPos m)
    (ht : (a,(0:Vec)) ∈ e.target) (hs : (e.symm (a,0)).2 ∈ interior S) :
    (0:Vec) ∈ interior (m.pos a '' S) := by
  have hj : ContinuousAt (fun y => (a,y)) (0 : Vec) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hk : ContinuousAt (fun y => (e.symm (a,y)).2) (0 : Vec) :=
    ((e.continuousAt_symm ht).comp hj).snd
  rw [mem_interior_iff_mem_nhds] at hs ⊢
  filter_upwards [hj.preimage_mem_nhds (e.open_target.mem_nhds ht),
    hk.preimage_mem_nhds hs] with y hy hz
  refine ⟨(e.symm (a,y)).2,hz,?_⟩
  have hr : e (e.symm (a,y)) = (a,y) := e.right_inv hy
  rw [he,sweepPos] at hr
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hr
  rw [h₁] at h₂
  exact h₂

theorem enter (hp : m.pos a x = 0) (hr : ContDiffAt ℝ 1 (sweepPos m) (a,x))
    (hd : ∀ z : ℝ × Vec, fderiv ℝ (sweepPos m) (a,x) z = (z.1,z.2 + z.1 • u))
    (hi : ∀ᶠ s in 𝓝[>] a, Metric.ball (x - (s-a) • u) ((s-a)*‖u‖) ⊆ S)
    (hu : u ≠ 0) : ∀ᶠ s in 𝓝[>] a, (0:Vec) ∈ interior (m.pos s '' S) := by
  let D := fderiv ℝ (sweepPos m) (a,x)
  have hin : Function.Injective D.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨s,y⟩ hy
    change fderiv ℝ (sweepPos m) (a,x) (s,y) = ((0:ℝ),(0:Vec)) at hy
    rw [hd] at hy
    obtain ⟨ht,hz⟩ := Prod.mk.inj hy
    change s = 0 at ht
    subst s
    simpa using hz
  let A := (LinearEquiv.ofInjectiveEndo D.toLinearMap hin).toContinuousLinearEquiv
  have hA : HasStrictFDerivAt (sweepPos m) (A : (ℝ × Vec) →L[ℝ] (ℝ × Vec)) (a,x) :=
    hr.hasStrictFDerivAt le_rfl
  have hv : A.symm (1,0) = (1,-u) := by
    apply A.injective
    rw [A.apply_symm_apply]
    change (1,0) = fderiv ℝ (sweepPos m) (a,x) (1,-u)
    rw [hd]
    simp
  let e := hA.toPartialHomeomorph (sweepPos m)
  have ha : sweepPos m (a,x) = (a,0) := Prod.ext rfl hp
  have ht : (a,(0:Vec)) ∈ e.target := ha ▸ hA.image_mem_toPartialHomeomorph_target
  have hx : e.symm (a,0) = (a,x) := by
    rw [← ha]
    exact hA.localInverse_apply_image
  have hD : HasFDerivAt e.symm (A.symm : (ℝ × Vec) →L[ℝ] (ℝ × Vec)) (a,0) := by
    rw [← ha]
    exact hA.to_localInverse.hasFDerivAt
  have hX : HasDerivAt (fun s => (e.symm (s,0)).2) (-u) a := by
    have h := hD.snd.comp_hasDerivAt (f := fun s => (s,(0:Vec))) a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a (0 : Vec)))
    change HasDerivAt (fun s => (e.symm (s,0)).2) (A.symm (1,0)).2 a at h
    rw [hv] at h
    exact h
  have hj : ∀ᶠ s in 𝓝 a, (s,(0:Vec)) ∈ e.target :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds ht)
  filter_upwards [entry_curve hX (congrArg Prod.snd hx) hi hu,
    eventually_nhdsWithin_of_eventually_nhds hj] with s hs hz
  exact entry_image (e := e) rfl hz hs

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.entry_curve
#print axioms Kasumi.FreeBoundary.Horizon.entry_image
#print axioms Kasumi.FreeBoundary.Horizon.enter
