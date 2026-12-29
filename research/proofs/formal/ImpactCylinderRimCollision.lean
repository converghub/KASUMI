import ImpactCylinderRimInvisible
import ImpactCylinderRimFlight

/-! The lower bound is pointwise in the actual aperture, including any
realized adaptive transcript. Both alternatives can have positive absolute
pressure and obey the same local, distributional and entropy laws. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open scoped Topology
variable {r c} {d : Arc} {T h L : ℝ}

theorem packet_congr {g : Arc} {u : Vec} (he : parameters c v = parameters g u) :
    packet c v T h = packet g u T h := by
  have hR : c.R = g.R := congrFun he 0
  have hσ : c.σ = g.σ := congrFun he 1
  have hy : v 1 = u 1 := congrFun he 2
  have hz : v 2 = u 2 := congrFun he 3
  simp only [packet,direct,curved,Rim.gap,root,hR,hσ,hy,hz]

theorem nearby_collision (hh : 0 < h) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k)
    (hc : Aperture c d h L) {n : ℕ} (hn : n < 4) (Q : Fin n → Query)
    {N : Set Quartet} (hN : N ∈ 𝓝 (packet c v T h)) :
    ∃ g u, Aperture g d h L ∧ u 0 = v 0 ∧ parameters c v ≠ parameters g u ∧
      packet g u T h ∈ N ∧ meter r f c d v T h ∘ Q = meter r f g d u T h ∘ Q := by
  obtain ⟨y,hy,hq⟩ := packet_kernel hn Q
  obtain ⟨t,ht',hd,hz⟩ := data_line (data_of_aperture v hh hT hc) y hN
  obtain ⟨g,w,hg,he⟩ := aperture_of_data hh hT hd
  let u : Vec := ![v 0,w 1,w 2]
  have hu : packet g u T h = packet c v T h + t • y := he
  refine ⟨g,u,hg,rfl,?_,hu.symm ▸ hz,?_⟩
  · intro heq
    have h₁ := (packet_congr (T := T) (h := h) v heq).trans hu
    exact (smul_ne_zero ht'.ne' hy) ((left_eq_add.mp h₁))
  rw [meter_eq f v hh (by linarith [hc.lower]) hc.upper.le hT ht,
      meter_eq f u hh (by linarith [hg.lower]) hg.upper.le hT ht,hu]
  funext i
  simp [read_add,read_scale,hq]

theorem realized_transcript (hh : 0 < h) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k)
    (hc : Aperture c d h (1/r.p.γ)) (hs : Rail.criticalSlip r ≤ r.d.V)
    {n : ℕ} (hn : n < 4) (Q : (Fin n → ℝ) → Fin n → Query) (s : Fin n → ℝ)
    (he : s = meter r f c d v T h ∘ Q s) :
    Motion r f c v ∧ positivePressure (flight r f c v) ∧
      ∃ g u, Motion r f g u ∧ positivePressure (flight r f g u) ∧
        Aperture g d h (1/r.p.γ) ∧ u 0 = v 0 ∧ parameters c v ≠ parameters g u ∧
        s = meter r f g d u T h ∘ Q s := by
  obtain ⟨g,u,hg,hu,hne,_,hk⟩ := nearby_collision f v hh hT ht hc hn (Q s) univ_mem
  exact ⟨flight_complete r f c v hs,(pressure_iff r f c v).mpr hc.headroom,g,u,
    flight_complete r f g u hs,(pressure_iff r f g u).mpr hg.headroom,hg,hu,hne,he.trans hk⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.packet_congr
#print axioms Kasumi.Impact.Atlas.Cylinder.nearby_collision
#print axioms Kasumi.Impact.Atlas.Cylinder.realized_transcript
