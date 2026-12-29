import ImpactCylinderRimReceipt
import ImpactCylinderRimProbe
import ImpactCylinderRimSymmetry

/-! The frame change leaves both deformation and stored energy intact.
Uniform positivity is asserted on the proven time window only. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open CrystalStability
open Control

def perturbation (x : X) (hy : Boost.pull v x 2 < 2) (a b : Vec) (δ t : ℝ) :=
  let B := (Boost.state v (Rail.layers r true j)).phase i
  let F := CrystalStability.variation (B.F x) a b t
  let s := Rail.phase r true j
  let Y := Boost.pull v x
  B.W F + (Rail.thermalEOS s.g (Rail.factor_pos i Y hy)).U (jac F / r.o.ρ)
    (Rail.entropy s (Rail.factor i Y) + t * δ)

def strong :=
  ∀ (x : X), 0 < x 0 → x 0 < Rail.horizon r →
    1 ≤ Boost.pull v x 2 → ∀ h : Boost.pull v x 2 < 2,
    ∀ (m n : Bool) (a b : Vec) (δ : ℝ), (a ≠ 0 ∧ b ≠ 0) ∨ δ ≠ 0 →
      0 < deriv (deriv (perturbation r v m n x h a b δ)) 0

theorem strong_flight : strong r v := by
  intro x ht hT hy hz m n a b δ hd
  have ht' : 0 < Boost.pull v x 0 := by rw [Boost.pull_time]; exact ht
  have hT' : Boost.pull v x 0 < Rail.horizon r := by rw [Boost.pull_time]; exact hT
  exact (Rail.ellipticity (Boost.pull v x) ht' hT' hy hz).2 n m a b δ hd

theorem active_flux {T : ℝ} (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    (∃ a b, Band c a b ∧ flux r f c v T a b .energy ≠ 0) ↔ active v := by
  constructor
  · rintro ⟨a,b,h,hx⟩
    by_contra hn
    simp only [active,not_or,ne_eq,not_not] at hn
    rw [(net_transfer f v h hT ht).2.2] at hx
    exact hx (by simp [bandWork,hn.1,hn.2])
  intro ha
  obtain ⟨hl,hr⟩ := half_transfer f v c hT ht
  by_cases hs : leftFlux r f c v T = 0
  · refine ⟨0,c.R/2,right_band c,fun he => ?_⟩
    change rightFlux r f c v T = _ at he
    obtain ⟨hg,hm⟩ := gains c hT
    have hy := (mul_eq_zero.mp (show mainGain c T * v 1 = 0 by linarith only [hs,he,hl,hr])).resolve_left
      (hg.trans hm).ne'
    have hz := (mul_eq_zero.mp (show sideGain c T * v 2 = 0 by linarith only [hs,he,hl,hr])).resolve_left
      hg.ne'
    exact ha.elim (fun h => h hy) (fun h => h hz)
  exact ⟨-(c.R/2),0,left_band c,hs⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.strong_flight
#print axioms Kasumi.Impact.Atlas.Cylinder.active_flux
