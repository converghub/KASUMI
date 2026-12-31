import ImpactCylinderRimNeighborhood

/-! Local surjectivity in the real coupled family. The same sample Mach
numbers and curls, positive pressures and all subarc mechanical net fluxes
hold throughout. Only the thermal observations distinguish the alternatives. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open scoped Topology

structure Alternative (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T : ℝ)
    (q : Rig) (g : Profile) : Prop where
  admissible : InteriorRun q c T
  motion : ∀ w, Motion q g c w
  positive : ∀ w, positivePressure (flight q g c w)
  pressureLaw : q.p = r.p
  material : q.material = r.material
  wave : q.o = r.o
  viscosity : q.d.ν = r.d.ν
  sampled : ∀ i t z M N ω, readings q g c v i t z M N ω ↔ readings r f c v i t z M N ω
  mechanical : ∀ w a b, Band c a b →
    flux q g c w T a b .mass = flux r f c w T a b .mass ∧
    (∀ k, flux q g c w T a b (.impulse k) = flux r f c w T a b (.impulse k)) ∧
    flux q g c w T a b .energy = flux r f c w T a b .energy

def possible (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T a b : ℝ) (x : Channels) :=
  ∃ q g, Alternative r f c v T q g ∧ physicalChannels (report q g c v T a b) = x

variable {r c} {T a b : ℝ}

theorem admissible_motion (hr : InteriorRun r c T) : Motion r f c v := by
  have hs := (Rail.critical_slip_nonpos r).mpr hr.order
  exact flight_complete _ _ _ _ (hs.trans r.d.slip.le)

theorem adjusted_alternative (hr : InteriorRun r c T) (d : Rail.Drive) (hν : d.ν = r.d.ν)
    (ht : InteriorRun {r with d := d} c T) (s : ℝ) (hs : -1 < s) :
    Alternative r f c v T {r with d := d} (varied f s hs) := by
  refine ⟨ht,fun w => admissible_motion _ w ht,fun w =>
    (pressure_iff _ _ _ _).mpr ht.pressure,rfl,rfl,rfl,hν,
    fun k => readings_unchanged f c v k r s hs d,?_⟩
  intro w u z hz
  obtain ⟨hm,hp,he⟩ := net_transfer (r:=r) f w hz hr.start (hr.duration.le.trans (min_le_left _ _))
  obtain ⟨hm',hp',he'⟩ := net_transfer (r:={r with d := d}) (varied f s hs) w hz ht.start
    (ht.duration.le.trans (min_le_left _ _))
  exact ⟨hm'.trans hm.symm,fun k => (hp' k).trans (hp k).symm,he'.trans he.symm⟩

theorem physical_interior (hr : InteriorRun r c T) (hb : Band c a b) :
    ∀ᶠ x in 𝓝 (physicalChannels (report r f c v T a b)), possible r f c v T a b x := by
  let m := report r f c v T a b
  let F := driftFront r f c T a b
  have hp : 0 < F := slope_positive f c hr.fixed hb.ordered hr.start
  have h₀ : ContinuousAt (fun z : Channels => z 0) (physicalChannels m) :=
    (continuous_apply _).continuousAt
  have hh : m.front - F < physicalChannels m 0 := sub_lt_self _ hp
  filter_upwards [range_open hr.start hb.ordered (centered_range f v hr hb),
    h₀.eventually (eventually_gt_nhds hh)] with x hx h₁
  let t := (x 0 - m.front)/F
  have ht : -1 < t := (lt_div_iff₀ hp).mpr (by linarith)
  let d := adjusted hr.start hb.ordered hx
  let g := varied f t ht
  obtain ⟨hd,hf,hs,hl⟩ := adjusted_channels g v hr hb.ordered hx
  have he : (report {r with d := d} g c v T a b).front = x 0 := by
    refine (profiled_front f c v hr.fixed t ht d).trans ?_
    change m.front + (x 0-m.front)/F * F = _
    rw [div_mul_cancel₀ _ hp.ne']
    ring
  refine ⟨_,_,adjusted_alternative f v hr d rfl (adjusted_run hr hb.ordered hx) t ht,?_⟩
  funext k
  fin_cases k
  · exact he
  · exact hd
  · exact hf
  · exact hs
  exact hl

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.admissible_motion
#print axioms Kasumi.Impact.Atlas.Cylinder.adjusted_alternative
#print axioms Kasumi.Impact.Atlas.Cylinder.physical_interior
