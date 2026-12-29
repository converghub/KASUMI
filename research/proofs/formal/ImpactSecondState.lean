import ImpactSecondTimeline

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! The selected states are exactly those of the five-source film.
The volume rate uses minus heat flux dotted with the temperature
gradient, and the actual squared relative drift in the bath. -/

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def state (z : X) : Body :=
  if z 0 ≤ S.arrive then
    if z 0 ≤ 0 then (sheet d b i (waiting w)).atPoint z
    else (sheet d b i (crossing w)).atPoint z
  else (sheet d b i (coupled w)).atPoint z

def entropy (S : Stack) (b : Bool) (m : Matter) (B : Body) (z : X) : ℝ :=
  match m with
  | .gas => specific S.gas.a.g B z
  | .liquid => specific S.liquid.g B z / factor b z
  | .solid => Real.log (B.θ z)

def localRate (m : Matter) (B : Body) (z : X) : ℝ :=
  match m with
  | .gas => 0
  | .liquid => (viscosity B z + B.ρ z * drift d (z 0)^2) / B.θ z -
      (∑ j : Axis, B.q z j * dx j.succ B.θ z) / (B.θ z)^2
  | .solid => viscosity B z / B.θ z

def value (S : Stack) (b : Bool) (m : Matter) (B : Body) (k : Slot) (z : X) :=
  (mass B k z * entropy S b m B z + Fin.cases 0 (B.q z) k / B.θ z, localRate d m B z)

def flux : Current := fun k z =>
  (value d S b (S.material z) (state d w b i z) k z).1

def rate : Scalar := fun z =>
  localRate d (S.material z) (state d w b i z) z

def observe (T : Tile) (k : Slot) (z : X) := (T.flux k z,T.rate z)

theorem observe_beside (m : Line) (U V : Tile) (k : Slot) (z : X) :
    observe (beside m U V) k z =
      if z 1 ≤ pos m (z 0) then observe U k z else observe V k z := by
  simp only [observe,beside,Entropy.beside]
  split <;> rfl

theorem observe_across (t : ℝ) (U V : Tile) (k : Slot) (z : X) :
    observe (across t U V) k z =
      if z 0 ≤ t then observe U k z else observe V k z := by
  simp only [observe,across,Entropy.across]
  split <;> rfl

theorem zero_heat (B : Body) (k : Slot) (z : X) (h : B.q z = 0) :
    Fin.cases 0 (B.q z) k / B.θ z = 0 := by
  rw [h]
  cases k using Fin.cases <;> exact zero_div _

theorem gas_value (S : Stack) (a e : ℝ) (l r : Line) (B : Body) (s : ℝ)
    (k : Slot) (z : X) (h : B.q z = 0) :
    observe (gas a e l r b S.gas.a.g B s) k z = value d S b .gas B k z := by
  simp only [observe,gas,value,entropy,localRate,zero_heat B k z h,add_zero,Pi.zero_apply,
    mul_comm (mass B k z)]

theorem liquid_value (S : Stack) (A : Fluid) (u a e : ℝ) (l r : Line) (k : Slot)
    (z : X) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) (hg : A.g = S.liquid.g) :
    observe (liquid d A u b i a e l r) k z = value d S b .liquid (wet d A u b i) k z := by
  let B := wet d A u b i
  have hf : (∑ j : Axis, B.q z j * dx j.succ B.θ z) =
      -conductivity d A b z * (∑ j : Axis, (dx j.succ B.θ z)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show B.q z j = _ from wet_fourier d A u b i z hz j]
    ring
  have he : specific S.liquid.g B z = A.entropy := by rw [←hg]; rfl
  simp only [observe,liquid,cell,wetEntropyFlux,wet_entropy_scaled,value,entropy,localRate,
    wetProduction,wet_drag]
  change (_,_) = (mass B k z * (specific S.liquid.g B z / factor b z) + _,
    (viscosity B z + B.ρ z * drift d (z 0)^2) / B.θ z -
      (∑ j : Axis, B.q z j * dx j.succ B.θ z) / (B.θ z)^2)
  rw [he,hf,neg_mul,neg_div,sub_neg_eq_add]
  rfl

theorem solid_value (S : Stack) (A : Solid.Material) (v a e : ℝ) (l r : Line)
    (k : Slot) (z : X) :
    observe (solid d A v b a e l r) k z = value d S b .solid (plate d A v b) k z := by
  rw [value,zero_heat _ _ _ rfl,add_zero]
  rfl

theorem incoming_value (k : Slot) (z : X) :
    observe (incoming w b) k z = value d S b .gas ((initialGas w).atPoint z) k z := by
  simp only [incoming,observe_beside,initialGas,Row.atPoint,Row.east]
  split <;> exact gas_value d b S _ _ _ _ _ _ _ _ rfl

theorem reflected_value (a e : ℝ) (k : Slot) (z : X) :
    observe (reflected w b a e) k z = value d S b .gas (w.gas.atPoint z) k z := by
  have hm : (S.gas.middle S.liquid.load S.gasSignal 0 0).q z = 0 := by
    unfold Incident.middle
    split <;> rfl
  simp only [reflected,Window.gas,Incident.track]
  split
  · exact gas_value d b S _ _ _ _ _ _ _ _ rfl
  simp only [observe_beside,Incident.packet,Row.atPoint,Row.east]
  split_ifs
  · exact gas_value d b S _ _ _ _ _ _ _ _ rfl
  · exact gas_value d b S _ _ _ _ _ _ _ _ hm
  exact gas_value d b S _ _ _ _ _ _ _ _ rfl

theorem rebound_value (k : Slot) (z : X) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    observe (rebound d w b i) k z =
      value d S b .liquid ((sheet d b i (returnFlow S)).atPoint z) k z := by
  simp only [rebound,returnFlow]
  split
  · exact liquid_value d b i S _ _ _ _ _ _ _ _ hz rfl
  simp only [observe_beside,sheet,Row.atPoint,Row.east]
  split
  · exact liquid_value d b i S _ _ _ _ _ _ _ _ hz rfl
  exact liquid_value d b i S _ _ _ _ _ _ _ _ hz (S.water.out_g S.load)

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.observe_beside
#print axioms Kasumi.Impact.Film.Second.observe_across
#print axioms Kasumi.Impact.Film.Second.zero_heat
#print axioms Kasumi.Impact.Film.Second.gas_value
#print axioms Kasumi.Impact.Film.Second.liquid_value
#print axioms Kasumi.Impact.Film.Second.solid_value
#print axioms Kasumi.Impact.Film.Second.incoming_value
#print axioms Kasumi.Impact.Film.Second.reflected_value
#print axioms Kasumi.Impact.Film.Second.rebound_value
