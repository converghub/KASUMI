import ImpactCylinderRimRetune

/-! Continuity of the reconstructed material parameters and exact
realization of the prescribed bulk and slip channels. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open scoped Topology
variable {r c} {T a b : ℝ} {x : Channels}

theorem adjusted_channels (hr : InteriorRun r c T) (h : a < b) (hx : InRange r T a b x) :
    let m := report {r with d := adjusted hr.start h hx} f c v T a b
    m.drag = x 1 ∧ m.fluid = x 2 ∧ m.solid = x 3 ∧ m.slip = x 4 := by
  intro m
  let q := {r with d := adjusted hr.start h hx}
  obtain ⟨hd,hf,hs,hl⟩ := chamber_laws f c v (r := q) hr.fixed h hr.start
  have hT := hr.start
  have hB := block_positive r h
  have hν := r.d.viscosity
  have hα := shear_positive hr.start h hx
  have he := fade_pos hT
  have h₂ := hx.fluid
  have h₁ := hx.drag
  have hk : blockMass q a b = blockMass r a b := rfl
  refine ⟨hd.trans ?_,hf.trans ?_,hs.trans ?_,hl.trans ?_⟩
  · rw [hk,show q.d.W = driftFit r T a b x from rfl,driftFit,Real.sq_sqrt (by positivity)]
    field_simp
  · rw [hk,show q.d.ν = r.d.ν from rfl,show q.d.α = shearFit r T a b x from rfl,shearFit,
      Real.sq_sqrt (by positivity)]
    field_simp
  · rw [hk,show q.d.ν = r.d.ν from rfl,show q.d.α = shearFit r T a b x from rfl,
      show q.d.k = springFit r T a b x from rfl,springFit]
    field_simp
    ring
  rw [hk,show q.d.ν = r.d.ν from rfl,show q.d.α = shearFit r T a b x from rfl,
    show q.d.V = slipFit r T a b x from rfl,slipFit]
  field_simp

theorem centered_range (hr : InteriorRun r c T) (h : Band c a b) :
    InRange r T a b (physicalChannels (report r f c v T a b)) := by
  obtain ⟨_,_,_,_,hd,hf,_,hl⟩ := band_balance f v h hr.start
    (hr.duration.le.trans (min_le_left _ _))
  obtain ⟨ha,hk⟩ := fit_at_center f v hr h.ordered
  refine ⟨hd,hf,hl,hk.symm ▸ r.d.stiffness,?_⟩
  rw [permittedTime]
  rw [ha,hk]
  exact hr.duration

theorem range_open (hT : 0 < T) (h : a < b) (hx : InRange r T a b x) :
    ∀ᶠ z in 𝓝 x, InRange r T a b z := by
  have ha := shear_positive hT h hx
  have hk := hx.spring
  have hm := block_positive r h
  have hn := r.d.viscosity
  have h₁ : ContinuousAt (fun z : Channels => z 1) x := (continuous_apply _).continuousAt
  have h₂ : ContinuousAt (fun z : Channels => z 2) x := (continuous_apply _).continuousAt
  have h₃ : ContinuousAt (fun z : Channels => z 3) x := (continuous_apply _).continuousAt
  have h₄ : ContinuousAt (fun z : Channels => z 4) x := (continuous_apply _).continuousAt
  have hα : ContinuousAt (shearFit r T a b) x :=
    ((continuousAt_const.mul h₂).div_const _).sqrt
  have hκ : ContinuousAt (springFit r T a b) x := by
    unfold springFit
    apply ContinuousAt.div_const
    refine continuousAt_const.mul (continuousAt_const.sub (ContinuousAt.div
      (continuousAt_const.mul h₃) (continuousAt_const.mul (hα.pow _)) ?_))
    exact (by positivity : 7*blockMass r a b*(shearFit r T a b x)^2 ≠ 0)
  have ht : ContinuousAt (permittedTime r T a b) x := by
    unfold permittedTime
    refine (continuousAt_const.div hκ hk.ne').min ((continuousAt_const.div
      (continuousAt_const.mul hα) ?_).min (continuousAt_const.div
        ((continuousAt_const.mul hκ).mul hα) ?_))
    · exact (by positivity : 10*shearFit r T a b x ≠ 0)
    exact (by positivity : 10*springFit r T a b x*shearFit r T a b x ≠ 0)
  filter_upwards [h₁.eventually (eventually_gt_nhds hx.drag),h₂.eventually (eventually_gt_nhds hx.fluid),
    h₄.eventually (eventually_gt_nhds hx.slip),hκ.eventually (eventually_gt_nhds hx.spring),
    ht.eventually (eventually_gt_nhds hx.duration)] with z h₁' h₂' h₄' hκ' ht'
  exact ⟨h₁',h₂',h₄',hκ',ht'⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.adjusted_channels
#print axioms Kasumi.Impact.Atlas.Cylinder.centered_range
#print axioms Kasumi.Impact.Atlas.Cylinder.range_open
