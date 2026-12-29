import ImpactStableBook
import ImpactGermElliptic

/-! Rank-one and thermal stability of all reconstructions on a common nonzero time interval. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine
open Crossing (Profile)
open Curved (shock)
variable {r : Rig} {hp : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hp r.o.rise)
variable (f : Profile)

open Interface.Germ CrystalStability

theorem at_phase (j : Bool) {h : ℝ} (hh : 0 < h) :
    Interface.Germ.Agrees (thermalEOS (phase r true j).g hh) (lawFor v hh)
      (phase r true j).ρ⁻¹ (entropy (phase r true j) h) := by
  cases j
  · exact before v hh
  exact after v hh

theorem all_local_data (j : Bool) {h : ℝ} (hh : 0 < h) :
    let a := phase r true j
    ∀ᶠ p in 𝓝 (a.ρ⁻¹,entropy a h), ∀ n,
      iteratedFDeriv ℝ n (fun z : ℝ × ℝ => (lawFor v hh).U z.1 z.2) p =
      iteratedFDeriv ℝ n (fun z : ℝ × ℝ => (thermalEOS a.g hh).U z.1 z.2) p :=
  all_jets (at_phase v j hh)

variable (j : Bool) {x : X} (hy : x 2 < 2) (i : Bool)

def testedLine (a b : Vec) (c : ℝ) :=
  let B := (layers r true j).phase i
  rankEnergy B.W r.o.ρ⁻¹ (lawFor v (factor_pos i x hy)) (B.F x)
    (entropy (phase r true j) (factor i x)) a b c

theorem standard_volume :
    r.o.ρ⁻¹ * jac (((layers r true j).phase i).F x) = (phase r true j).ρ⁻¹ := by
  change r.o.ρ⁻¹ * jac (tilt (stretchJ r j) (angle r.d x)) = _
  rw [tilt_jac,phase_density,←phase_mass r j,mul_inv_rev,mul_comm,
    ←mul_assoc,mul_inv_cancel₀ (stretch_pos r j).ne',one_mul]

theorem equal_curvature (a b : Vec) (c : ℝ) :
    deriv (deriv (testedLine v j hy i a b c)) 0 =
    deriv (deriv (solidLine r.d (phase r true j) (speed r j) (stretchJ r j)
      r.o.ρ x hy i a b c)) 0 := by
  have H := at_phase v j (factor_pos i x hy)
  rw [←standard_volume (x := x) j i] at H
  let B := (layers r true j).phase i
  have h := Interface.Germ.rank_second H B.W a b c
  apply h.trans
  have he : rankEnergy B.W r.o.ρ⁻¹
      (thermalEOS (phase r true j).g (factor_pos i x hy)) (B.F x)
      (entropy (phase r true j) (factor i x)) a b c =
      solidLine r.d (phase r true j) (speed r j) (stretchJ r j) r.o.ρ x hy i a b c := by
    funext t
    simp only [rankEnergy,solidLine,div_eq_mul_inv,mul_comm (r.o.ρ⁻¹)]
    rfl
  rw [he]

theorem strong (ht : 0 < x 0) (hT : x 0 < horizon r) (hl : 1 ≤ x 2)
    (a b : Vec) (c : ℝ) (hne : (a ≠ 0 ∧ b ≠ 0) ∨ c ≠ 0) :
    0 < deriv (deriv (testedLine v j hy i a b c)) 0 := by
  rw [equal_curvature]
  exact (ellipticity x ht hT hl hy).2 j i a b c hne

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.at_phase
#print axioms Kasumi.Impact.Atlas.Rail.Stability.all_local_data
#print axioms Kasumi.Impact.Atlas.Rail.Stability.standard_volume
#print axioms Kasumi.Impact.Atlas.Rail.Stability.equal_curvature
#print axioms Kasumi.Impact.Atlas.Rail.Stability.strong
