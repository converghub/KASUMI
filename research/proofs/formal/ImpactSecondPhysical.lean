import ImpactSecondState

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Identification with the Eulerian film on the entire space-time
box, including the prescribed convention on shared faces. -/

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

theorem transit_value (S : Stack) (k : Slot) (z : X) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    observe (transit d b i S) k z =
      value d S b .liquid ((sheet d b i (travel S)).atPoint z) k z := by
  simp only [transit,travel,sheet,Row.atPoint,Row.east,observe_beside]
  split <;> exact liquid_value d b i S _ _ _ _ _ _ _ _ hz rfl

theorem driven_value (k : Slot) (z : X) :
    observe (driven d w b) k z =
      value d S b .solid ((sheet d b i (moving w)).atPoint z) k z := by
  simp only [driven,moving,sheet,Row.atPoint,Row.east,observe_beside]
  split <;> exact solid_value d b S _ _ _ _ _ _ _ _

theorem state_value (k : Slot) (z : X) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    observe (run d w b i) k z = value d S b (S.material z) (state d w b i z) k z := by
  rw [run,observe_across,state,Stack.material]
  split
  · rw [observe_across]
    split
    · have hx : (initialGas w).east = still 0 := rfl
      simp only [early,waiting,observe_beside,sheet,Row.atPoint,Row.east,hx,still_pos]
      split
      · exact incoming_value d w b k z
      split
      · exact liquid_value d b i S _ _ _ _ _ _ _ _ hz rfl
      exact solid_value d b S _ _ _ _ _ _ _ _
    have hx : (sheet d b i (travel S)).east = still S.depth := rfl
    simp only [middle,crossing,observe_beside,sheet,Row.atPoint,Row.east,hx,
      w.gas_ends.2.1,path_pos,still_pos,zero_add,sub_zero]
    split
    · split
      · exact reflected_value d w b _ _ k z
      exact transit_value d b i S k z hz
    exact solid_value d b S _ _ _ _ _ _ _ _
  simp only [late,coupled,observe_beside,sheet,Row.atPoint,Row.east,
    (return_ends d S b i).2.1,w.gas_ends.2.1,aligned,path_pos,zero_add,sub_zero]
  split
  · split
    · exact reflected_value d w b _ _ k z
    exact rebound_value d w b i k z hz
  exact driven_value d w b i k z

theorem physical_flux (k : Slot) (z : X) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    (run d w b i).flux k z = flux d w b i k z :=
  congrArg Prod.fst (state_value d w b i k z hz)

theorem physical_rate (z : X) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    (run d w b i).rate z = rate d w b i z :=
  congrArg Prod.snd (state_value d w b i 0 z hz)

def tested (φ : Scalar) := ∫ z in w.box, work φ (flux d w b i) z
def volumeSource (φ : Scalar) := ∫ z in w.box, φ z * rate d w b i z
def production (φ : Scalar) :=
  volumeSource d w b i φ + (run d w b i).slip (φ ∘ lip b) + fronts w b φ
def outflow (φ : Scalar) :=
  rightFlux d w b φ - leftFlux w φ + (run d w b i).outer φ
def net (φ : Scalar) :=
  (run d w b i).last φ - (run d w b i).first φ + outflow d w b i φ

theorem integrands (φ : Scalar) :
    work φ (run d w b i).flux =ᵐ[volume.restrict w.box] work φ (flux d w b i) ∧
    supply φ (run d w b i) =ᵐ[volume.restrict w.box] fun z => φ z * rate d w b i z := by
  have hm : MeasurableSet w.box := by rw [w.box_eq]; exact measurableSet_Icc
  constructor
  · filter_upwards [ae_restrict_mem hm] with z hz
    simp only [work,fun k => physical_flux d w b i k z hz.2.2.1]
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [supply,physical_rate d w b i z hz.2.2.1]

variable {φ : Scalar} (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
  (hp : ContDiff ℝ 1 φ)

include ho hn ht hp

theorem integrable :
    IntegrableOn (work φ (flux d w b i)) w.box volume ∧
    IntegrableOn (fun z => φ z * rate d w b i z) w.box volume := by
  have h := run_law d w b i ho hn ht hp
  obtain ⟨hx,hy⟩ := integrands d w b i φ
  exact ⟨Integrable.congr h.tested hx,Integrable.congr h.source hy⟩

theorem strip_balance : tested d w b i φ + production d w b i φ = net d w b i φ := by
  have h := (run_law d w b i ho hn ht hp).equation
  obtain ⟨hx,hy⟩ := integrands d w b i φ
  unfold tested production volumeSource net outflow
  rw [←integral_congr_ae hx,←integral_congr_ae hy]
  unfold Window.box
  unfold bulk at h
  linear_combination h

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.transit_value
#print axioms Kasumi.Impact.Film.Second.driven_value
#print axioms Kasumi.Impact.Film.Second.state_value
#print axioms Kasumi.Impact.Film.Second.physical_flux
#print axioms Kasumi.Impact.Film.Second.physical_rate
#print axioms Kasumi.Impact.Film.Second.integrands
#print axioms Kasumi.Impact.Film.Second.integrable
#print axioms Kasumi.Impact.Film.Second.strip_balance
