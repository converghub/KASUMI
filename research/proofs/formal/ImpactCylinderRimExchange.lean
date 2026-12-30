import ImpactCylinderRimFubini
import ImpactCylinderRimPrimitive

/-! Exact fluxes across the moving control volume, integrated over a
prescribed subarc. Motion along the cylinder axis does no work. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control
variable {r c} {T a b : ℝ}

theorem integrate_force (r : Rig) (w : Vec) (hT : 0 < T) (h : Band c a b) :
    let E := isotropic (moving c.R c.radius v) c.σ
    area (graph (moving c.R c.radius v)) (fun y => dot (force E y) w)
      (Control.unit (window r c v T a b)) = bandWork c w T a b := by
  dsimp only
  rw [window,Boost.unit_slab v band_spatial]
  have he : (fun y => dot (force (isotropic (moving c.R c.radius v) c.σ) y) w) =
      (fun y => dot (force (Rim.energy c) y) w) ∘ Boost.chart v (Rim.sheet c).k.succ := by
    funext y
    rw [moving_force]
    rfl
  rw [he,moving]
  have hi := advect_area (Rim.sheet c) v (fun y => dot (force (Rim.energy c) y) w)
    (Control.unit (slab 0 T (sides r c T a b)))
  exact hi.trans ((integrate_band r hT h _ (force_profile w c)).trans (work_formula w T h))

theorem integrate_momentum (r : Rig) (k : Axis) (hT : 0 < T) (h : Band c a b) :
    area (graph (moving c.R c.radius v))
      (fun y => force (isotropic (moving c.R c.radius v) c.σ) y k)
      (Control.unit (window r c v T a b)) = bandWork c (Surface.step k) T a b := by
  have he (u : Vec) : dot u (Surface.step k) = u k := by
    simp [dot,Surface.step,Pi.single_apply]
  simpa only [he] using integrate_force v r (Surface.step k) hT h

theorem integrate_energy (r : Rig) (hT : 0 < T) (h : Band c a b) :
    area (graph (moving c.R c.radius v))
      (Surface.power (isotropic (moving c.R c.radius v) c.σ))
      (Control.unit (window r c v T a b)) = bandWork c v T a b := by
  have he : Surface.power (isotropic (moving c.R c.radius v) c.σ) =
      fun y => dot (force (isotropic (moving c.R c.radius v) c.σ) y) v := by
    funext y
    rw [moving_power,moving_force]
  rw [he]
  exact integrate_force _ _ _ hT h

def flux (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T a b : ℝ) (q : Flow.Qty) :=
  net (flight r f c v) (Flow.summed q) (window r c v T a b) (fun _ => 1)

theorem net_transfer (h : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    flux r f c v T a b .mass = 0 ∧
    (∀ k, flux r f c v T a b (.impulse k) = 2 * bandWork c (Surface.step k) T a b) ∧
    flux r f c v T a b .energy = 2 * bandWork c v T a b := by
  have hx := band_sample h hT ht
  have hk := Boost.moved_compact v band_spatial hx.compact
  have ha : cell (window r c v T a b) ⊆ strip r c v := by
    rw [window_frame]
    exact preimage_mono hx.inside
  obtain ⟨hm,hp,he⟩ := surface_cell (smooth_flight r f c v) (flight_conserves r f c v) hk ha
  refine ⟨hm,fun k => ?_,?_⟩
  · have h₁ := hp k
    simp only [films,Fintype.sum_bool,← two_mul] at h₁
    exact h₁.trans (congrArg (2 * ·) (integrate_momentum v r k hT h))
  simp only [films,Fintype.sum_bool,← two_mul] at he
  exact he.trans (congrArg (2 * ·) (integrate_energy v r hT h))

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.integrate_force
#print axioms Kasumi.Impact.Atlas.Cylinder.integrate_momentum
#print axioms Kasumi.Impact.Atlas.Cylinder.integrate_energy
#print axioms Kasumi.Impact.Atlas.Cylinder.net_transfer
