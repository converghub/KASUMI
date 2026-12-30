import ImpactReleaseLawState
import ImpactSecondSources

/-! Identification with the physical entropy current and the mechanical
source at every point of the box. In the release only the transverse
component of the heat flux contributes to the temperature contraction. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge MeasureTheory
open Kasumi.Impact.Film.Second (observe value localRate entropy supply box_ae fronts leftFlux rightFlux)

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {z : X}

def flux : Current := fun k z => (value d S b (S.material z) (field d w b i z) k z).1

def rate : Scalar := fun z => localRate d (S.material z) (field d w b i z) z

theorem fan_value (a : Fluid) (u x t : ℝ) (k : Slot) (ht : t < z 0)
    (hc : 0 < Fan.C a u (Fan.xi x t z)) (hy : z 2 ∈ Set.Icc (0 : ℝ) 1)
    (hg : a.g = S.liquid.g) :
    (entropyFlux d a u x t b i k z,production d a u x t b i z) =
      value d S b .liquid (branch d a u x t b i) k z := by
  let B := branch d a u x t b i
  have hs : specific S.liquid.g B z = a.entropy := by
    rw [←hg]
    change a.g.cv * (Real.log (Fan.P a u (Fan.xi x t z) - a.g.pInf + a.g.pInf) -
      a.g.γ * Real.log (Fan.rho a u (Fan.xi x t z))) = _
    rw [sub_add_cancel,Fan.isentropic a u hc]
    rfl
  have hf : (∑ j : Axis, B.q z j * dx j.succ B.θ z) =
      -(transverseK d a u x t b z * (dx 2 B.θ z)^2) := by
    simp only [B,Fin.sum_univ_three,fourier d a u x t b i ht hc hy]
    simp +decide [jointNormal]
    ring
  change (_,_) = value d S b .liquid B k z
  simp only [entropyFlux,production,drag_heat,wet_entropy_scaled,value,entropy,localRate,
    hs,hf,neg_div,sub_neg_eq_add]
  rfl

section
variable (hn : Expanding S)
include hn

theorem state_value (k : Slot) (hz : z ∈ w.box) :
    observe (run d w b i) k z = value d S b (S.material z) (field d w b i z) k z := by
  rw [tile_selection d w b i hn hz,state_selection d w b i hn hz]
  split
  · rename_i hf
    rw [fan_material w hn hz hf]
    simp only [observe,expansion,fanTile,Film.Second.cell,fanRate,if_pos hf.1]
    exact fan_value d b i _ _ _ _ k hf.1 (selected_sound w hn hz hf) hz.2.2.1 rfl
  exact Film.Second.state_value d w b i k z hz.2.2.1

theorem physical_flux (k : Slot) (hz : z ∈ w.box) :
    (run d w b i).flux k z = flux d w b i k z :=
  congrArg Prod.fst (state_value d w b i hn k hz)

theorem physical_rate (hz : z ∈ w.box) : (run d w b i).rate z = rate d w b i z :=
  congrArg Prod.snd (state_value d w b i hn 0 hz)

theorem integrands (φ : Scalar) :
    work φ (run d w b i).flux =ᵐ[MeasureTheory.volume.restrict w.box] work φ (flux d w b i) ∧
    supply φ (run d w b i) =ᵐ[MeasureTheory.volume.restrict w.box] fun z => φ z * rate d w b i z := by
  constructor
  · filter_upwards [box_ae w] with z hz
    simp only [work,fun k => physical_flux d w b i hn k hz]
  filter_upwards [box_ae w] with z hz
  rw [supply,physical_rate d w b i hn hz]

end

def tested (φ : Scalar) := ∫ z in w.box, work φ (flux d w b i) z
def volumeSource (φ : Scalar) := ∫ z in w.box, φ z * rate d w b i z
def outflow (φ : Scalar) :=
  rightFlux d w b φ - leftFlux w φ + (run d w b i).outer φ

theorem integrable (ho : S.Oriented) (h : Expanding S) (ht : d.start ≤ w.start)
    {φ : Scalar} (hp : ContDiff ℝ 1 φ) :
    IntegrableOn (work φ (flux d w b i)) w.box MeasureTheory.volume ∧
    IntegrableOn (fun z => φ z * rate d w b i z) w.box MeasureTheory.volume := by
  have law := run_law d w b i ho h ht hp
  obtain ⟨hx,hy⟩ := integrands d w b i h φ
  exact ⟨Integrable.congr law.tested hx,Integrable.congr law.source hy⟩

theorem strip_balance (ho : S.Oriented) (h : Expanding S) (ht : d.start ≤ w.start)
    {φ : Scalar} (hp : ContDiff ℝ 1 φ) :
    tested d w b i φ + volumeSource d w b i φ + (run d w b i).slip (φ ∘ lip b) +
      fronts w b φ = (run d w b i).last φ - (run d w b i).first φ + outflow d w b i φ := by
  have eqn := (run_law d w b i ho h ht hp).equation
  obtain ⟨hx,hy⟩ := integrands d w b i h φ
  unfold tested volumeSource outflow
  rw [←integral_congr_ae hx,←integral_congr_ae hy]
  unfold Window.box
  unfold bulk at eqn
  linear_combination eqn

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.fan_value
#print axioms Kasumi.Impact.Film.Release.Second.state_value
#print axioms Kasumi.Impact.Film.Release.Second.physical_flux
#print axioms Kasumi.Impact.Film.Release.Second.physical_rate
#print axioms Kasumi.Impact.Film.Release.Second.integrands
#print axioms Kasumi.Impact.Film.Release.Second.integrable
#print axioms Kasumi.Impact.Film.Release.Second.strip_balance
