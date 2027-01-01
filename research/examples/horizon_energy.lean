import traction_frame

/-! Relative mechanical energy tested against a time-dependent ambient
velocity. The cross term uses the momentum law at a frozen time parameter.
Only the test function is differentiated in that parameter. -/
noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open MeasureTheory Set Traction Filter

variable {m : Motion} {b : Body} {c T t : ℝ} {v : Vec → Vec} {W : ℝ × Vec → Vec}

def relative (m : Motion) (b : Body) (c : ℝ) (W : ℝ × Vec → Vec) (t : ℝ) :=
  m.total b c t - (∫ x, pair (m.vel t x) (W (t,m.pos t x)) ∂b.mass) +
    (∫ x, sq (W (t,m.pos t x)) ∂b.mass) - 2*b.base/dilation c t^3

theorem space_time_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Vec → E} (hf : ContDiff ℝ 1 f) (t : ℝ) (x u : Vec) :
    fderiv ℝ f (t,x) (1,u) =
      fderiv ℝ (fun y => f (t,y)) x u + fderiv ℝ f (t,x) (1,0) := by
  have hg : HasDerivAt (fun s : ℝ => x + s • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  have hs := ((hf.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable
    le_rfl _).hasFDerivAt.comp_hasDerivAt 0 hg
  have ht := (hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const 0 t).prodMk hg)
  have he := hs.unique ht
  simp only [zero_smul,add_zero,Function.comp_def,id_eq] at he
  rw [he,← map_add]
  simp

theorem time_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Vec → E} (hf : ContDiff ℝ 1 f) (t : ℝ) (x : Vec) :
    HasDerivAt (fun s => f (s,x)) (fderiv ℝ f (t,x) (1,0)) t :=
  (hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt
    (f := fun s => (s,x)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem material_test (h : Evolution m b c T v) (ht : t ∈ Icc 0 T)
    {f : ℝ × Vec → ℝ} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun s => ∫ x, f (s,m.pos s x) ∂b.mass)
      (∫ x, fderiv ℝ f (t,m.pos t x) (1,m.vel t x) ∂b.mass) t := by
  let F := fun s q x => f (q,m.pos s x)
  let D := fun s q x => fderiv ℝ f (q,m.pos s x) (1,0)
  have hs (s : ℝ) : ContDiff ℝ 1 (fun x => f (s,x)) :=
    hf.comp ((contDiff_const (c := s)).prodMk contDiff_id)
  have hc (s q) : Continuous (F s q) :=
    (hs q).continuous.comp (h.pos.comp (continuous_const.prodMk continuous_id))
  have hd : Continuous (fun p : (ℝ × ℝ) × Vec => D p.1.1 p.1.2 p.2) :=
    ((hf.continuous_fderiv le_rfl).comp
      (continuous_fst.snd.prodMk (h.pos.comp (continuous_fst.fst.prodMk continuous_snd)))).clm_apply
      continuous_const
  have hg := moving_integral (b := b) (F := F) (D := D) (h.mass t ht _ (hs t))
    (hasDerivAt_id' t) (fun _ _ _ => time_slice hf _ _) hc hd
  have hr := h.regular t ht
  have ha : Integrable (fun x => fderiv ℝ (fun y => f (t,y)) (m.pos t x) (m.vel t x))
      b.mass := on_compact_integrable b.compact b.mass_inside
    ((((hs t).continuous_fderiv le_rfl).comp hr.position).clm_apply hr.velocity)
  have hb : Integrable (D t t) b.mass :=
    on_compact_integrable b.compact b.mass_inside (hd.comp ((continuous_const (y := (t,t))).prodMk continuous_id))
  refine hg.congr_deriv ?_
  rw [one_mul,← integral_add ha hb]
  exact integral_congr_ae (Eventually.of_forall fun _ => (space_time_split hf _ _ _).symm)

theorem momentum_test (h : Evolution m b c T v) (hw : ContDiff ℝ 1 W) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => ∫ x, pair (m.vel s x) (W (s,m.pos s x)) ∂b.mass)
      ((∫ x, pair (m.vel t x) (fderiv ℝ W (t,m.pos t x) (1,m.vel t x)) ∂b.mass) -
        (∫ x, m.tension (fun y => W (t,y)) t x ∂b.shear) +
        (∫ x, m.traction b c (fun y => W (t,y)) t x ∂b.vol)) t := by
  let F := fun s q x => pair (m.vel s x) (W (q,m.pos s x))
  let D := fun s q x => pair (m.vel s x) (fderiv ℝ W (q,m.pos s x) (1,0))
  have hs (s : ℝ) : ContDiff ℝ 1 (fun x => W (s,x)) :=
    hw.comp ((contDiff_const (c := s)).prodMk contDiff_id)
  have hc (s q) : Continuous (F s q) :=
    Motion.pair_continuity (h.vel.comp (continuous_const.prodMk continuous_id))
      ((hs q).continuous.comp (h.pos.comp (continuous_const.prodMk continuous_id)))
  have hd : Continuous (fun p : (ℝ × ℝ) × Vec => D p.1.1 p.1.2 p.2) :=
    Motion.pair_continuity (h.vel.comp (continuous_fst.fst.prodMk continuous_snd))
      (((hw.continuous_fderiv le_rfl).comp
        (continuous_fst.snd.prodMk (h.pos.comp (continuous_fst.fst.prodMk continuous_snd)))).clm_apply
        continuous_const)
  have hq (s q) (x : Vec) : HasDerivAt (fun r => F s r x) (D s q x) q := by
    have hk := (dotMap (m.vel s x)).hasFDerivAt.comp_hasDerivAt q (time_slice hw q (m.pos s x))
    simpa only [Function.comp_def,dot_apply,F,D] using hk
  have hg := moving_integral (b := b) (F := F) (D := D) (h.momentum t ht _ (hs t)).2.2
    (hasDerivAt_id' t) hq hc hd
  have hr := h.regular t ht
  have ha : Integrable (m.transport (fun y => W (t,y)) t) b.mass :=
    on_compact_integrable b.compact b.mass_inside (Motion.pair_continuity hr.velocity
      ((((hs t).continuous_fderiv le_rfl).comp hr.position).clm_apply hr.velocity))
  have hb : Integrable (D t t) b.mass :=
    on_compact_integrable b.compact b.mass_inside (hd.comp ((continuous_const (y := (t,t))).prodMk continuous_id))
  have he : (∫ x, pair (m.vel t x) (fderiv ℝ W (t,m.pos t x) (1,m.vel t x)) ∂b.mass) =
      (∫ x, m.transport (fun y => W (t,y)) t x ∂b.mass) + ∫ x, D t t x ∂b.mass := by
    rw [← integral_add ha hb]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [space_time_split hw t (m.pos t x) (m.vel t x),Motion.transport,D,← dot_apply,map_add]
  refine hg.congr_deriv ?_
  rw [he]
  ring

theorem relative_rate (h : Evolution m b c T v) (hw : ContDiff ℝ 1 W)
    (ht : t ∈ Icc 0 T) (hp : 0 < dilation c t) :
    ∃ z, HasDerivAt (relative m b c W) z t ∧ z ≤
      -6*rate c t*m.load b c t +
      (∫ x, m.tension (fun y => W (t,y)) t x ∂b.shear) -
      (∫ x, m.traction b c (fun y => W (t,y)) t x ∂b.vol) +
      (∫ x, pair (W (t,m.pos t x) - m.vel t x)
        (fderiv ℝ W (t,m.pos t x) (1,m.vel t x)) ∂b.mass) + 6*rate c t*b.base/dilation c t^3 := by
  have hs := material_test h ht (Motion.sq_c1.comp hw)
  have hd (p : ℝ × Vec) (q : ℝ × Vec) :
      fderiv ℝ (sq ∘ W) p q = pair (W p) (fderiv ℝ W p q) := by
    rw [fderiv_comp p (Motion.sq_c1.differentiable le_rfl _)
      (hw.differentiable le_rfl _),ContinuousLinearMap.comp_apply,Motion.sq_rate]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [hd,Function.comp_apply] at hs
  obtain ⟨u,hu,hu'⟩ := h.energy t ht
  refine ⟨_,((hu.sub (momentum_test h hw ht)).add hs).sub (potential_rate hp (2*b.base)),?_⟩
  let d := fun x => fderiv ℝ W (t,m.pos t x) (1,m.vel t x)
  have hr := h.regular t ht
  have hc : Continuous d :=
    ((hw.continuous_fderiv le_rfl).comp (continuous_const.prodMk hr.position)).clm_apply
      (continuous_const.prodMk hr.velocity)
  have ha : Integrable (fun x => pair (W (t,m.pos t x)) (d x)) b.mass :=
    on_compact_integrable b.compact b.mass_inside (Motion.pair_continuity
      (hw.continuous.comp (continuous_const.prodMk hr.position)) hc)
  have hb := on_compact_integrable b.compact b.mass_inside (Motion.pair_continuity hr.velocity hc)
  have he : (∫ x, pair (W (t,m.pos t x) - m.vel t x) (d x) ∂b.mass) =
      (∫ x, pair (W (t,m.pos t x)) (d x) ∂b.mass) - (∫ x, pair (m.vel t x) (d x) ∂b.mass) := by
    rw [← integral_sub ha hb]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pair,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  unfold d at he
  rw [he]
  simp only [div_eq_mul_inv]
  linarith only [hu']

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.space_time_split
#print axioms Kasumi.FreeBoundary.Horizon.time_slice
#print axioms Kasumi.FreeBoundary.Horizon.material_test
#print axioms Kasumi.FreeBoundary.Horizon.momentum_test
#print axioms Kasumi.FreeBoundary.Horizon.relative_rate
