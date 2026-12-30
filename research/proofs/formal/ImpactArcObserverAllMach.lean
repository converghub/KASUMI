import ImpactArcObserverTracking

/-! Concrete non-vacuity for every incident laboratory Mach number, every strictly supersonic normal shock Mach number and arbitrary prescribed incoming vorticity. The full material family shares the same moving-box calibration. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

open Rail.Window (boundary)
open Reinforced (experiment)
variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S) (v : Models r)

open Control
open Rail.AppMaterial (tracking)
open Rail (Drive build)

def certified :=
  let E := scene f c h v
  (∀ G, observable E G ↔ ∃ m : Models r, G = m.F ∧
      Calorimetry.loads E G = curved r f c (Rail.Stability.heat m)) ∧
  (∀ (P : Protocol E) (s : Gauge E),
    (∀ G, observable E G → logbook P G = logbook P v.F → display s G = display s v.F) ↔
      gain f c h v s = 0 ∨ hidden r ∈ probes P ∨
        ∃ u ∈ windows P, gain f c h v u ≠ 0) ∧
  (∀ T, 0 < T → T ≤ r.d.ν/r.d.k →
    ∃ u : Sensor E, Test u.φ ∧ u.φ (Rim.crossing r c (T/2) 0) = 1 ∧
      0 < gain f c h v (positiveGauge u) ∧
      ∀ m : Models r, ∀ i, 0 < Flow.heats E.p (Calorimetry.loads E m.F) u.φ i) ∧
  ∀ T L (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (hL : 0 < L),
    let φ := Control.unit (slab 0 T (tracking r c L))
    let u := meter f c h v hT ht hL
    recorded E φ = ENNReal.ofReal (flux r * (2*T*c.R)) • Measure.dirac (hidden r) ∧
    (0 < gain f c h v u) ∧ ∀ m : Models r,
    let q := (display u m.F - intercept f c h v u) / (2*T*c.R)
    q = Rail.Stability.heat m ∧ ∀ ws a b (g : Rim.Sample r c ws a b),
      Calorimetry.book (region f c h v g) m.F = Rail.Window.report r f c S ws a b q

theorem verify : certified f c h v := by
  refine ⟨matches_loads f c h v,decidable_record f c h v,fun _ ht hT => ?_,
    fun _ _ t u l => ⟨box_mass f c h v t u l,nonzero f c h v t u l,
      fun m => ⟨recover f c h v t u l m,fun _ _ _ => recover_book f c h v t u l m⟩⟩⟩
  obtain ⟨z,hz,_,hi,_,_,hg,hj⟩ := sensor f c h v ht hT
  exact ⟨z,hz,hi,hg,hj⟩

theorem all_mach (d : Drive) (g : StiffPhase.EOS) {ρ γ M N : ℝ}
    (hρ : 0 < ρ) (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N)
    (ω : ℝ) (T : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    let r := build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ
    ∃ p : Profile, (∀ y ∈ T, p.u y = 1) ∧ (∀ y, |p.u y - 1| < ε) ∧
      0 < Reinforced.mixedMargin r ∧ 0 < cap r ∧ 0 < d.ν/d.k ∧
      (∃ v : Models r, Rail.Stability.heat v = cap r/2) ∧
      (∀ w ≥ Reinforced.weight r, MaterialConditions r w (Reinforced.material r w)) ∧
      ∀ w S (h : MaterialConditions r w S), Rail.Window.Complete r S w ∧
        ∀ c : Rim.Arc, (∀ y, face (shock r.D) y 2 = -1/2 → ∀ i,
          Rail.Window.Measured r p c S y i M N ω) ∧
          ∀ v : Models r, certified p c h v := by
  intro R
  obtain ⟨p,ho,hp,_,hm,hq,ht,hw,hv⟩ := Rail.Window.full d g hρ hγ hM hN ω T hε
  exact ⟨p,ho,hp,hm,hq,ht,(exact_choice (positive_solid R) _).mpr
    ⟨half_pos hq,half_lt_self hq⟩,hw,fun k A ha =>
      ⟨(hv k A ha).1,fun a => ⟨((hv k A ha).2 a).2.2.1,verify p a ha⟩⟩⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.verify
#print axioms Kasumi.Impact.Atlas.ArcObserver.all_mach
