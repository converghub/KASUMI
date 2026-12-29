import ImpactArcProfileObserve

/-! The analytic CAE profile realizes arbitrary prescribed Mach numbers and curl
inside a curved three-phase chamber with a nondegenerate inverse problem. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology


variable (d : Drive) (g : StiffPhase.EOS) (c : Rim.Arc)
variable {ρ γ M N ε : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N)
variable (ω : ℝ) (he : 0 < ε) (hu : ε < 1)

open Stability

include hM in
theorem calibrated :
    let R := build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ
    let f := profile (design ω he hu N)
    (∀ x : X, x 2 = -1/2 → Observable R f x M N ω) ∧
    (∀ y, |f.u y-1| ≤ ε/2) ∧
    Flow.CoupledLaw (Rim.mesh R f c) (Rim.loads R f c) (Rim.domain R c) ∧
    Flow.Distribution (Rim.mesh R f c) (Rim.loads R f c) (Rim.domain R c) ∧
    Surface.Conserves (Rim.mesh R f c) (Rim.membranes c) (Rim.domain R c) ∧
    PerfectSlip R ∧ Rim.SecondLaw R f c ∧ Rim.MixtureLaw R f c ∧
    (∀ w : Models R, Persistent R f c w) ∧
    ∀ φ, Sees R φ →
      0 < width R φ ∧
      (∀ x, (∃ w : Models R, Persistent R f c w ∧ arcHeats R f c φ (Stability.heat w) 0 = x) ↔
        x ∈ Ioo (floor R f φ) (floor R f φ + width R φ)) ∧
      ∀ y e, (∀ w : Models R, |arcHeats R f c φ (Stability.heat w) 0-y| ≤ e) ↔
        |y-middle R f φ| + width R φ/2 ≤ e := by
  intro R f
  obtain ⟨hp,hs,hm,_⟩ := Rim.build_entropy f c d g ⟨γ,N,hγ,hN⟩ (M-N) hρ
  exact ⟨fun _ hx => central R ω he hu hM rfl hx,fun y =>
    (full_bound (design ω he hu N) (y+1/2)).trans (amplitude_le _),Rim.law R f c,
    Rim.distribution R f c,Rim.conserved R f c,hp,hs,hm,persists f c,fun _ => Stability.sharp f c R⟩

theorem full_ledger {r : Rig} {T : ℝ} (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    let f := inlet r ω he hu
    let A := Control.slab 0 T (Rim.chamber r c T)
    let m := Rim.ledger r f c (Rim.chamber r c T) 0 T
    Flow.Distribution (Rim.mesh r f c) (Rim.loads r f c) (Control.cell A) ∧
    (∀ n k, Control.net (Rim.mesh r f c) (Flow.flux n k) A (fun _ => 1) =
      account (Flow.source n k) (Flow.rhs (Rim.loads r f c) n k) (Rim.mesh r f c)
        (Control.unit A)) ∧
    Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip :=
  Rim.balance (Rim.sample hT ht)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.calibrated
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.full_ledger
