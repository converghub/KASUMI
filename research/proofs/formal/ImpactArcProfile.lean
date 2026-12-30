import ImpactArcProfilePhysics
import ImpactArcProfilePointAccuracy

/-! One calibrated arc profile for the physical balance and the nine section
outputs. Analytic truncation, projected means and the returned intervals
have distinct guarantees. The last also give a checkable error bound on
any midpoint, without sampling a reference solution. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def midpoint (z : Band) := (z.lo+z.hi)/2
def halfSpan (z : Band) := (z.hi-z.lo)/2

theorem midpoint_error {z : Band} {x : ℝ} (hz : Holds z x) :
    |x-midpoint z| ≤ halfSpan z := by
  rw [abs_le,midpoint,halfSpan]
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem midpoint_relative {z : Band} {x : ℝ} (hz : Holds z x) {b : ℕ}
    (hp : 0 < z.lo) (he : (z.hi-z.lo)*2^b ≤ 2*z.lo) :
    Relative b x (midpoint z) := by
  refine ⟨hp.trans_le hz.1, (midpoint_error hz).trans ?_⟩
  rw [halfSpan,le_div_iff₀ (by positivity)]
  linarith [hz.1]

theorem accuracy (p : Shape) {R N : ℝ} (hR : 0 < R) (hN : 1 < N) (b : ℕ) :
    let q := pointRun p R N b
    Evaluates q ∧ SectionHolds q p R ∧
    (30 ≤ b →
      Relative b (reading (lower R) (fun _ => 1)) (areaEstimate R (b/2)) ∧
      Relative b (reading (lower R) (sound p)) (lowerEstimate p R (b/2)) ∧
      Relative b (reading (above R) (sound p)) (gasEstimate p R (b/2)) ∧
      Relative b (reading (strip R) (fun y => (sound p y)⁻¹))
        (inverseEstimate p R (b/4+2))) ∧
    (80 ≤ b → b ≤ 1024 → ∀ u v : Bool,
      let r := side u q.root
      let k := side v q.kernel
      Relative b (reading (lower R) (sound p)) (fromMeans p R r k) ∧
      Relative b (reading (above R) (sound p)) (complementMeans p R r k)) :=
  ⟨point_evaluates p hR hN b,point_enclosure p hR hN b,
    relative_accuracy p hR,fun hl hu => projected_accuracy p hR hN hl hu⟩

variable (d : Drive) (g : StiffPhase.EOS) (c : Rim.Arc)
variable {ρ γ M N ε : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N)
variable (ω : ℝ) (he : 0 < ε) (hu : ε < 1)

include hM in
theorem calibrated_section :
    let r := build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ
    let p := design ω he hu N
    let f := profile p
    (∀ x : X, x 2 = -1/2 → Observable r f x M N ω) ∧
    Flow.Distribution (Rim.mesh r f c) (Rim.loads r f c) (Rim.domain r c) ∧
    Surface.Conserves (Rim.mesh r f c) (Rim.membranes c) (Rim.domain r c) ∧
    Rim.SecondLaw r f c ∧ Rim.MixtureLaw r f c ∧
    (∀ T, 0 < T → T ≤ r.d.ν/r.d.k →
      let m := Rim.ledger r f c (Rim.chamber r c T) 0 T
      Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip) ∧
    (∀ b, SectionHolds (pointRun p c.R N b) p c.R) ∧
    (∀ q : Request, Evaluates q → Holds q.curl ω → Holds q.shock N →
      Holds q.variation ε → Holds q.radius c.R → SectionHolds q p c.R) := by
  intro r p f
  obtain ⟨hx,_,_,hd,hc,_,hs,hm,_⟩ := calibrated d g c hρ hγ hM hN ω he hu
  refine ⟨hx,hd,hc,hs,hm,?_,point_enclosure p c.radius hN,?_⟩
  · intro T hT ht
    exact (full_ledger c ω he hu (r := r) hT ht).2.2
  · intro q hq hw hn hv hr
    exact section_enclosure hq ⟨c.radius,hr,⟨ω,N,hw,hn,rfl⟩,hv⟩

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.midpoint_error
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.midpoint_relative
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.accuracy
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.calibrated_section
