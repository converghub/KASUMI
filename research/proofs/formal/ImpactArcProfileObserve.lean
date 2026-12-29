import ImpactArcProfileVortex

/-! An arbitrary signed curl and the normal Mach number are independent. The
laboratory speed is prescribed at the centre rather than at a vanishing density. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (r : Rig) {ε M : ℝ} (ω : ℝ) (he : 0 < ε) (hu : ε < 1)

def design (N : ℝ) : Shape := ⟨ω/N,ε,he,hu⟩
def inlet := profile (design ω he hu r.p.M)

theorem central (hM : 0 ≤ M) (hd : r.D = M-r.p.M)
    {x : X} (hx : x 2 = -1/2) :
    Observable r (inlet r ω he hu) x M r.p.M ω := by
  apply observation _ _ _ hM
  · rw [hx,show (inlet r ω he hu).u (-1/2) = 1 from (peak _).1,mul_one]
    exact hd
  rw [hx,show deriv (inlet r ω he hu).u (-1/2) = _ from (peak _).2,neg_div]
  rfl

theorem all_curls (x : X) :
    let f := inlet r ω he hu
    let w := ω * shapeFactor (design ω he hu r.p.M) (x 2)
    Crossing.curlZ ((air r false f).phase false) x = w ∧
    Crossing.curlZ ((air r true f).phase false) x = w / (Crossing.down r.p).m ∧
    |w| ≤ |ω| := by
  intro f w
  have h : Crossing.curlZ (Crossing.branch f r.p (Crossing.up r.p) r.D) x = w := by
    rw [Crossing.curl_formula,show deriv f.u (x 2) = _ from (slope _ _).deriv]
    change -r.p.M * (-(ω/r.p.M)*_) = ω * _
    have hn := zero_lt_one.trans r.p.incident
    rw [←mul_assoc,neg_mul_neg,mul_div_cancel₀ _ hn.ne']
  refine ⟨h,?_,?_⟩
  · rw [eq_div_iff (Crossing.down r.p).density.ne',mul_comm,←h]
    exact (Crossing.vorticity _ _ _ _).symm
  · unfold w
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (peak_bound _ _)

theorem centre_nonempty (c : Rim.Arc) (t : ℝ) (ht : 0 < t) (hb : t < r.d.ν/r.d.k) :
    let x : X := ![t,r.D*t,-1/2,0]
    x ∈ Rim.domain r c ∧ level (Curved.shock r.D) x = 0 ∧
      0 < level (Rim.graph c) x ∧ level (plane 0) x < 0 := by
  intro x
  have h := Cylinder.height_lt c.R c.radius 0
  have hd := (lt_div_iff₀' r.d.stiffness).mp hb
  rw [Curved.shock_level,Rim.level_eq,plane_level]
  simp [x,Rim.domain,domain,ht,hd,c.radius]
  constructor <;> norm_num
  linarith

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.central
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.all_curls
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.centre_nonempty
