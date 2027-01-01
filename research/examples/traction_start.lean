import traction_rate
import reaction_material

/-! Start from a stress-free placement with unrestricted initial velocity.
The initial momentum equation forces zero material acceleration at every
label, even though the first stress rate can already be nonzero. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled MeasureTheory Set

structure Launch (m : Motion) (b : Body) (c T : ℝ) : Prop where
  smooth : ContDiff ℝ 2 (fun p : ℝ × Vec => m.pos p.1 p.2)
  start : m.pos 0 = id
  velocity : ∀ t x, HasDerivAt (fun s => m.pos s x) (m.vel t x) t
  momentum : ∀ t ∈ Set.Icc 0 T, m.Momentum b c t

variable {m : Motion} {b : Body} {c T : ℝ}

theorem initial_gradient (hi : m.pos 0 = id) (x : Vec) : m.F 0 x = eye := by
  change spatial (m.pos 0) x = eye
  rw [hi,spatial_id]

theorem initial_tension (hi : m.pos 0 = id) (v : Vec → Vec) (x : Vec) :
    m.tension v 0 x = 0 := by
  rw [Motion.tension,initial_gradient hi]
  simpa only [one_smul] using work_scale 1 (spatial v (m.pos 0 x))

theorem initial_traction (hi : m.pos 0 = id) (b : Body) (c : ℝ) (v : Vec → Vec) (x : Vec) :
    m.traction b c v 0 x = 0 := by
  simp [Motion.traction,Motion.compression,Motion.ambient,Motion.J,initial_gradient hi,jac,Matrix.det_fin_three,
    eye,exterior,dilation]

theorem initial_momentum_iff (hi : m.pos 0 = id) {a : ℝ → Vec → Vec}
    (ha : m.Accelerating b a 0) :
    m.Momentum b c 0 ↔ ∀ x ∈ b.region, a 0 x = 0 := by
  have hz : m.materialTest b c 0 (fun _ => 0) := by
    constructor
    · intro f
      rw [show m.tension f.val 0 = fun _ => 0 from funext (initial_tension hi _),
        show m.traction b c f.val 0 = fun _ => 0 from funext (initial_traction hi _ _ _)]
      exact ⟨integrable_zero _ _ _,integrable_zero _ _ _⟩
    · intro f
      simp [Motion.forcing,pair,initial_tension hi,initial_traction hi]
  rw [Motion.momentum_iff ha]
  constructor
  · intro hm x hx
    have hc : Continuous (a 0) := ha.acc.comp (continuous_const.prodMk continuous_id)
    exact Motion.material_unique (by rw [hi]; exact continuous_id)
      (by rw [hi]; exact injOn_id _) hc continuous_const hm hz hx
  · intro h
    refine ⟨hz.1,fun f => Eq.trans (integral_congr_ae ?_) (hz.2 f)⟩
    filter_upwards [b.mass_inside] with x hx
    rw [h x hx]

theorem startup (h : Launch m b c T) (hT : 0 < T) :
    ∃ a : ℝ → Vec → Vec, (∀ t, m.Accelerating b a t) ∧ ∀ x ∈ b.region, a 0 x = 0 := by
  let X := fun p : ℝ × Vec => m.pos p.1 p.2
  let V := fun p : ℝ × Vec => m.vel p.1 p.2
  have he : V = fun p => fderiv ℝ X p (1,0) := by
    funext p
    exact (h.velocity p.1 p.2).unique
      ((h.smooth.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt
        (f := fun s => (s,p.2)) p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)))
  have hv : ContDiff ℝ 1 V := by
    rw [he]
    exact (h.smooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  let a := fun s x => fderiv ℝ V (s,x) (1,0)
  have ha (t : ℝ) : m.Accelerating b a t := by
    refine ⟨h.smooth.continuous,hv.continuous,
      (hv.continuous_fderiv le_rfl).clm_apply continuous_const,
      1,one_pos,fun x _ s _ => ⟨h.velocity s x,?_⟩⟩
    exact (hv.differentiable le_rfl (s,x)).hasFDerivAt.comp_hasDerivAt
      (f := fun u => (u,x)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  exact ⟨a,ha,(initial_momentum_iff h.start (ha 0)).mp (h.momentum 0 ⟨le_rfl,hT.le⟩)⟩

end Kasumi.FreeBoundary.Traction
#print axioms Kasumi.FreeBoundary.Traction.initial_gradient
#print axioms Kasumi.FreeBoundary.Traction.initial_tension
#print axioms Kasumi.FreeBoundary.Traction.initial_traction
#print axioms Kasumi.FreeBoundary.Traction.initial_momentum_iff
#print axioms Kasumi.FreeBoundary.Traction.startup
