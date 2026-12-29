import ImpactCylinderRimElliptic
import ImpactCylinderRimSpeed

/-! Joint result on a fixed positive time interval. Fluxes are taken on
co-moving chambers, and the comparison integrates only the drag mode.
A nonzero transverse velocity can be chosen at every positive Mach. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control

structure Motion : Prop where
  smooth : Flow.SmoothFlux (flight r f c v)
  localLaw : Flow.CoupledLaw (flight r f c v) (traction r f c v) (strip r c v)
  distribution : Flow.Distribution (flight r f c v) (traction r f c v) (strip r c v)
  tagged : presents (flight r f c v) (films c v) (strip r c v)
  contact : OnEdges (Attached (traction r f c v) (films c v)) (flight r f c v) (strip r c v)
  balance : Conserves (flight r f c v) (films c v) (strip r c v)
  pressure : positivePressure (flight r f c v) ↔ Rim.gap c < 1/r.p.γ
  each : eachLaw r f c v
  mixture : combinedLaw r f c v
  material : strong r v
  duration : 0 < Rail.horizon r
  meets : ∀ z, |z| < c.R/2 →
    let t := Rail.horizon r / 2
    cross r c v t z ∈ chamber r c v (Rail.horizon r) ∧
    level (graph (moving c.R c.radius v)) (cross r c v t z) = 0 ∧
    level (Boost.graph v (shock r.D)) (cross r c v t z) = 0
  detect : (∃ z φ, |z| < c.R/2 ∧ Detection r f c v (Rail.horizon r) z φ) ↔ active v
  netPower : (∃ a b, Band c a b ∧ flux r f c v (Rail.horizon r) a b .energy ≠ 0) ↔ active v
  bands : ∀ a b, Band c a b →
    let T := Rail.horizon r
    let q := flight r f c v
    let J := traction r f c v
    let w := window r c v T a b
    Flow.Distribution q J (cell w) ∧
    (∀ n k, net q (Flow.flux n k) w (fun _ => 1) =
      account (Flow.source n k) (Flow.rhs J n k) q (Control.unit w)) ∧
    (∀ n, 0 < net q (heatCurrent r c v n) w (fun _ => 1)) ∧
    Balance.Closed (report r f c v T a b) ∧
    flux r f c v T a b .energy = 2 * bandWork c v T a b ∧
    (r.D = 0 → ∃ n, ∀ N ≥ n, accepted r f c v T a b N)

theorem flight_complete (hc : Rail.criticalSlip r ≤ r.d.V) : Motion r f c v := by
  have hT : 0 < Rail.horizon r := Rail.horizon_pos
  have ht : Rail.horizon r ≤ r.d.ν / r.d.k := min_le_left _ _
  have hm := Rim.mixture_of_streams r f c (Rim.second_law r f c hc)
  refine ⟨smooth_flight _ _ _ _,flight_law _ _ _ _,flight_distribution _ _ _ _,
    films_present _ _ _ _,films_attached _ _ _ _,flight_conserves _ _ _ _,pressure_iff _ _ _ _,
    (each_iff _ _ _ _).mpr hc,(combined_iff _ _ _ _).mpr ((Rim.mixture_law_iff r f c).mp hm),
    strong_flight _ _,hT,fun z hz => ⟨crossing_in r c v hT hz,cross_location r c v _ _⟩,
    detection_iff r f c v hT ht hc,active_flux r f c v hT ht,?_⟩
  intro a b hb
  obtain ⟨hd,hq,hl,_⟩ := band_balance f v hb hT ht
  exact ⟨hd,hq,fun n => entropy_in_band f v n hb hT ht hc,hl,
    (net_transfer f v hb hT ht).2.2,fun hD => certified_band f v hD hb hT ht⟩

variable {M N γ ρ ε : ℝ}

theorem all_mach (d : Rail.Drive) (g : StiffPhase.EOS) (hρ : 0 < ρ)
    (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N)
    (y z ω : ℝ) (S : Finset ℝ) (hε : 0 < ε) :
    let R := Rail.build d ⟨γ,N,hγ,hN⟩ 0 g hρ
    (∃ (u : ℝ) (w : Vec) (p : Profile), 0 < u ∧ w 1 = y ∧ w 2 = z ∧
      (∀ x ∈ insert (-1/2) S, p.u x = u) ∧ (∀ x, |p.u x - u| < ε) ∧
      (∀ i t Z, readings R p c w i t Z M N ω) ∧
      Motion R p c w ∧ ∀ t Z, 0 < t → t < Rail.horizon R → |Z| < c.R/2 →
      point (waveFace R p c w t Z) ∈ strip R c w ∧
      Flow.Contacts (traction R p c w) (waveFace R p c w t Z)) ↔
    (M = 0 → y = 0 ∧ z = 0) := by
  intro R
  constructor
  · rintro ⟨_,w,p,_,hy,hz,_,_,h,_⟩ hm
    have he : labSquare R p c w false 0 0 = 0 := by
      rw [labSquare,(h false 0 0).1,hm]
      norm_num
    exact ⟨hy.symm.trans ((lab_zero _ _ _ _ _ _ _).mp he).2.1,
      hz.symm.trans ((lab_zero _ _ _ _ _ _ _).mp he).2.2⟩
  intro h
  obtain ⟨u,w,p,hu,hy,hz,hs,hp,he⟩ := realize R c rfl hM y z ω h S hε
  have hc : Rail.criticalSlip R ≤ R.d.V :=
    (Rim.second_law_iff R p c).mp (Rim.build_second_law p c d _ 0 g hρ)
  refine ⟨u,w,p,hu,hy,hz,hs,hp,he,flight_complete R p c w hc,?_⟩
  intro t Z ht hT hZ
  exact ⟨(wave_location R p c w ht (hT.trans_le (min_le_left _ _)) hZ).1,
    wave_contact _ _ _ _ _ _⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.flight_complete
#print axioms Kasumi.Impact.Atlas.Cylinder.all_mach
