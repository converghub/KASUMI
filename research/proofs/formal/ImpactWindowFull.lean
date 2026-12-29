import ImpactWindowFace
import ImpactWindowJointRisk

/-! Full-window theorem for the reinforced cylindrical class. The laboratory Mach number may vanish. The normal shock Mach number is strictly greater than one. The reference model without reinforcement is not extended. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

open Curved (shock)

theorem full (d : Drive) (g : StiffPhase.EOS) {ρ γ M N : ℝ}
    (hρ : 0 < ρ) (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N)
    (ω : ℝ) (T : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    let r := build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ
    ∃ f : Profile, (∀ y ∈ T, f.u y = 1) ∧ (∀ y, |f.u y - 1| < ε) ∧
      PerfectSlip r ∧ 0 < mixedMargin r ∧ 0 < cap r ∧ 0 < d.ν/d.k ∧
      (∀ w ≥ Reinforced.weight r, MaterialConditions r w (Reinforced.material r w)) ∧
      ∀ w S, MaterialConditions r w S → Complete r S w ∧
        ∀ c : Rim.Arc,
          Rim.Sample r c (Rim.chamber r c (d.ν/d.k)) 0 (d.ν/d.k) ∧
          Unchanged r f c S (Rim.chamber r c (d.ν/d.k)) 0 (d.ν/d.k) ∧
          (∀ y, face (shock r.D) y 2 = -1/2 → ∀ i, Measured r f c S y i M N ω) ∧
          ∀ y, face (shock r.D) y 2 < 2 → ∀ v : Models r,
            Flow.Contacts (curved r f c (Stability.heat v)) (boundary r f c S y) := by
  intro r
  obtain ⟨f,ho,ha,hb,hp,ht,_,hm,hq,hs,_,hc⟩ :=
    all_mach ⟨1,1,one_pos,one_pos⟩ d g hρ hγ hM hN ω T hε
  exact ⟨f,ha,hb,hp,hm,hq,ht,fun _ => direct,fun w S h =>
    ⟨hc w S h,fun c => ⟨hs c,unchanged f c h (hs c),
      fun y hy => measured_mach f c y S hy (ho _ hy),
      fun y hy v => contacts f c y h v hy⟩⟩⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.full
