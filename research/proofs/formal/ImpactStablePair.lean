import ImpactStableCeiling
import ImpactStableTag
import ImpactRailSolid

/-! One material reconstruction gives the same two germs and an explicit split for every tag. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

variable (a : Fluid) {δ : ℝ} (hp : 0 < a.p) (hd : 0 < δ)

structure Reconstruction (a : Fluid) (hp : 0 < a.p) {δ : ℝ} (hd : 0 < δ) where
  F : Plane → ℝ
  stable : Envelope.Stable F
  match_pair : Matches (traces a hp hd) F

variable {a hp hd} (w : Reconstruction a hp hd)

def heat := loss a hd w.F

theorem heat_mem : heat w ∈ Ioo 0 (ceiling a δ) :=
  (interval a hp hd _).mp ⟨w.F,w.stable,w.match_pair,rfl⟩

theorem realize (a : Fluid) {δ : ℝ} (hp : 0 < a.p) (hd : 0 < δ) (q : ℝ) :
    (∃ w : Reconstruction a hp hd, heat w = q) ↔ q ∈ Ioo 0 (ceiling a δ) := by
  constructor
  · rintro ⟨w,rfl⟩
    exact heat_mem w
  intro h
  obtain ⟨F,H,E,e⟩ := (interval a hp hd q).mpr h
  exact ⟨⟨F,H,E⟩,e⟩

variable {h : ℝ} (hh : 0 < h)

def lawFor := tagged w.stable hh

theorem before : Interface.Germ.Agrees (thermalEOS a.g hh) (lawFor w hh)
    a.ρ⁻¹ (entropy a h) := same a w.stable hh w.match_pair.1

theorem after : Interface.Germ.Agrees (thermalEOS a.g hh) (lawFor w hh)
    (a.post δ hd.le).ρ⁻¹ (entropy (a.post δ hd.le) h) :=
  same (a.post δ hd.le) w.stable hh w.match_pair.2

include hh in
theorem cross_tag :
    encode h ((a.post δ hd.le).ρ⁻¹,entropy a h) =
      corner (traces a hp hd) := by
  simp only [encode,traces,corner,thermalStation,Envelope.fst,Envelope.snd,
    entropy,div_mul_cancel₀ _ hh.ne',div_one]

theorem measured_heat : a.Z δ *
    ((lawFor w hh).U (a.post δ hd.le).ρ⁻¹ (entropy (a.post δ hd.le) h) -
     (lawFor w hh).U (a.post δ hd.le).ρ⁻¹ (entropy a h)) = heat w := by
  simp only [lawFor,tagged,at_station _ hh,cross_tag (hp := hp) (hd := hd) hh]
  rfl

theorem measured_work : a.Z δ *
    ((lawFor w hh).U (a.post δ hd.le).ρ⁻¹ (entropy a h) -
      (lawFor w hh).U a.ρ⁻¹ (entropy a h)) = a.input δ - heat w := by
  have H := Envelope.split _ (m := a.Z δ) w.match_pair
  rw [total,←loss_eq] at H
  simp only [lawFor,tagged,at_station _ hh,cross_tag (hp := hp) (hd := hd) hh]
  exact eq_sub_of_add_eq H

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.heat_mem
#print axioms Kasumi.Impact.Atlas.Rail.Stability.realize
#print axioms Kasumi.Impact.Atlas.Rail.Stability.before
#print axioms Kasumi.Impact.Atlas.Rail.Stability.after
#print axioms Kasumi.Impact.Atlas.Rail.Stability.cross_tag
#print axioms Kasumi.Impact.Atlas.Rail.Stability.measured_heat
#print axioms Kasumi.Impact.Atlas.Rail.Stability.measured_work
