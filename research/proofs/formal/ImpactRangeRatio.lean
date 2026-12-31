import ImpactRangeCapacity

/-! Eliminating density is exact for a fixed equation of state. The ratio assigned to the two condensed phases can be set independently of the mechanical chamber fluxes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}

variable {r q : Rig} {c : Arc} {T a b M N ω ρ : ℝ} {v : Vec} {x : Channels}

variable (p : Params) (G : StiffPhase.EOS) {d : Drive} {ξ : ℝ}


def exposure (T a b : ℝ) := 2*T*(b-a)

theorem exposure_pos (hT : 0 < T) (hab : a < b) : 0 < exposure T a b :=
  mul_pos (by positivity) (sub_pos.mpr hab)

def setup (p : Params) (G : StiffPhase.EOS) (hρ : 0 < ρ) (d : Drive) :=
  Rail.build d p 0 G hρ

def Separated (p : Params) (G : StiffPhase.EOS) (c : Arc) (T a b : ℝ)
    (S : Set ℝ) (f : Profile) (x : Channels) (ξ w : ℝ) :=
  ∃ (ρ : ℝ) (hρ : 0 < ρ) (d : Drive) (g : Profile),
    d.ξ = ξ ∧ Preserves S f g ∧ Realized (setup p G hρ d) g c T a b x ∧
    exposure T a b*material (setup p G hρ d) = w

theorem reference (hρ : 0 < ρ) (hp : Rim.gap c < 1/p.γ) (hT : 0 < T) (hb : Band c a b) :
    Fixture (base p G hρ) c T a b := ⟨rfl,le_rfl,hp,hT,hb⟩

theorem split_amount {w : ℝ} (hT : 0 < T) (hab : a < b) (hw : 0 < w) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), exposure T a b * material (base p G hρ) = w := by
  have he := exposure_pos hT hab
  obtain ⟨ρ,hρ,hh⟩ := density_for p G (div_pos hw he)
  exact ⟨ρ,hρ,by rw [hh,mul_div_cancel₀ _ he.ne']⟩


def visible (p : Params) (c : Arc) (T a b : ℝ) (S : Set ℝ) (f : Profile) :=
  exposure T a b * Crossing.heatFactor p * mass (transverse c) S f

def Share (p : Params) (c : Arc) (T a b : ℝ) (S : Set ℝ) (f : Profile) (h w : ℝ) :=
  0 < w ∧ if transverse c (closure S)ᶜ = 0 then h = visible p c T a b S f + w else
    visible p c T a b S f + w < h

theorem specification (hT : 0 < T) (hab : a < b) :
    Allowed r c T a b S f h ↔
      Share r.p c T a b S f h (exposure T a b*material r) := by
  rw [Share,and_iff_right (mul_pos (exposure_pos hT hab) (material_pos r)),Allowed]
  rw [floorHeat,value,mul_add,←mul_assoc,visible,exposure]

theorem general_share {w : ℝ} (hp : Rim.gap c < 1/p.γ) (hT : 0 < T) (hb : Band c a b)
    (he : ξ ∈ Ioo (0:ℝ) 1) :
    Separated p G c T a b S f x ξ w ↔
      Share p c T a b S f (x 0) w ∧ Tail x ∧ demand x ≤ ceiling p G a b := by
  constructor
  · rintro ⟨ρ,hρ,d,g,hd,hg,hr,hw⟩
    have hu : Feasible (base p G hρ) c T a b S f x (fun u => u.ξ = ξ) :=
      ⟨d,g,hd,hg,hr⟩
    have hj := (fixed_material he (reference p G hρ hp hT hb)).mp hu
    rw [specification hT hb.ordered,capacity_scaled] at hj
    rw [←hw]
    exact hj
  rintro ⟨hw,hx,hl⟩
  obtain ⟨ρ,hρ,hy⟩ := split_amount p G hT hb.ordered hw.1
  have hu := fixed_material (f:=f) (S:=S) (x:=x) he (reference p G hρ hp hT hb)
  rw [specification hT hb.ordered,hy,capacity_scaled] at hu
  obtain ⟨d,g,hd,hg,hr⟩ := hu.mpr ⟨hw,hx,hl⟩
  exact ⟨ρ,hρ,d,g,hd,hg,hr,hy⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.exposure_pos
#print axioms Kasumi.Impact.Atlas.Realization.reference
#print axioms Kasumi.Impact.Atlas.Realization.split_amount
#print axioms Kasumi.Impact.Atlas.Realization.specification
#print axioms Kasumi.Impact.Atlas.Realization.general_share
