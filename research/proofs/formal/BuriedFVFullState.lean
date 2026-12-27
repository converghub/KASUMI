import BuriedFVPrimitiveBounds

/-! Componentwise error against the semidiscrete dynamics for all phases and all three coordinates. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

structure StateRadius (a : Range) (B : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (q r : Cell) (ev eT : ℝ) : Prop where
  mass : ∀ i, (q i).ρ=(r i).ρ
  velocity : ∀ i k, |(q i).v k-(r i).v k| ≤ ev
  momentum : ∀ i k, |BuriedFV.momentum q i k-BuriedFV.momentum r i k| ≤ j i*density a*ev
  temperature : ∀ i, |EulerRay.temp (g L hL) q i-EulerRay.temp (g L hL) r i| ≤ eT
  pressure : ∀ i, |(q i).p-(r i).p| ≤ j i*density a*eT
  total : ∀ i, |totalE L hL q i-totalE L hL r i| ≤ j i*density a*(|B| *ev+eT)

theorem state_radius {x y u v rz rd : ℝ} (e : Box a x y) (f : Box a u v)
    (hz : ModeBound z x u rz) (hd : ModeBound d y v rd) :
    StateRadius a B L hL (phase a D B α u v) (phase a D B α x y)
      (z*rz) (thermalRadius z d rz rd) := by
  have hm (i : I) := (mul_pos (SlipShock.j_pos i) (density_pos a)).le
  refine ⟨fun _ => rfl,flow_bound D B hz,?_,?_,?_,?_⟩
  · intro i k
    simp only [momentum,phase,←mul_sub,abs_mul,abs_of_nonneg (hm i)]
    exact mul_le_mul_of_nonneg_left (flow_bound D B hz i k) (hm i)
  · intro i
    rw [temperature D B α L hL f,temperature D B α L hL e]
    exact primitive_bound α hz hd i
  · intro i
    rw [unclip D B α f,unclip D B α e,←mul_sub,abs_mul,abs_of_nonneg (hm i)]
    exact mul_le_mul_of_nonneg_left (primitive_bound α hz hd i) (hm i)
  intro i
  rw [totalE,totalE,total D B α L hL f,total D B α L hL e]
  exact conservative_bound D B α L hz hd i

theorem corrected_radius (n : ℕ) (e : Box a z d) (w : Schedule a H) :
    StateRadius a B L hL (solution a D α z d H.sum B) (corrected n a D α z d H B)
      (z*radius n a slipRate H)
      (thermalRadius z d (radius n a slipRate H) (radius n a gapRate H)) :=
  state_radius D B α L hL (corrected_move n w e).output
    (exact_box e (allowed_time w).1) (z_bound n w e.nonneg)
    (d_bound n w (thermal_order e))

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.state_radius
#print axioms Kasumi.BuriedFV.corrected_radius
