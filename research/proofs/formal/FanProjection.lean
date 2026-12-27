import FanRow

/-! For every phase, the unique conservative projection dissipates zero drag power under the very same autonomous law that heats it strictly on both sides of a shock. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

theorem energy_diagonal :
    (fun q : Cell => FrontHeat.E (g L hL i) (q i))=
      probe (diagonal 0 0 (1/2) 0 (1/2) 0 (1/2) 1 (L i)) i := by
  rw [total_probe]
  funext q
  simp only [probe,totalProbe,diagonal,quad]
  ring

include ht
theorem mass_projection :
    cell h D B z α t (fun q => (q i).ρ) = size t*(shadow a D B z α p t i).ρ := by
  rw [show (fun q : Cell => (q i).ρ)=probe (diagonal 1 0 0 0 0 0 0 0 0) i by
      ext;simp [probe,diagonal,quad],quadratic h ht,shadow,row_mass _ _ _ _ _ _ _ ht.1]
  unfold quad mass BuriedFV.density
  ring

theorem momentum_projection (k : V) :
    cell h D B z α t (fun q => (q i).ρ*(q i).v k) =
      size t*((shadow a D B z α p t i).ρ*(shadow a D B z α p t i).v k) := by
  rw [←mul_assoc,shadow,row_mass _ _ _ _ _ _ _ ht.1]
  fin_cases k
  · erw [show (fun q : Cell => (q i).ρ*(q i).v 0)=probe (diagonal 0 1 0 0 0 0 0 0 0) i by
        ext;simp [probe,diagonal,quad,mul_comm],quadratic h ht]
    simp [quad,mass,BuriedFV.density,row]
    ring
  · erw [show (fun q : Cell => (q i).ρ*(q i).v 1)=probe (diagonal 0 0 0 1 0 0 0 0 0) i by
        ext;simp [probe,diagonal,quad,mul_comm],quadratic h ht]
    simp [quad,mass,BuriedFV.density,row]
    ring
  erw [show (fun q : Cell => (q i).ρ*(q i).v 2)=probe (diagonal 0 0 0 0 0 1 0 0 0) i by
      ext;simp [probe,diagonal,quad,mul_comm],quadratic h ht]
  simp [quad,mass,BuriedFV.density,row]
  ring

theorem energy_projection :
    cell h D B z α t (fun q => FrontHeat.E (g L hL i) (q i)) =
      size t*FrontHeat.E (g L hL i) (shadow a D B z α p t i) := by
  rw [energy_diagonal,quadratic h ht,shadow,
    row_total _ _ _ _ _ _ _ _ _ (fun k => shadow_floor α k h ht) ht.1]
  unfold quad extensive mass BuriedFV.density kinetic shadowT size
  linear_combination -2*j i*scaled_background a α t - j i*(s i)^2*scaled_spread a p t

theorem unique_projection (q : Cell) :
    ConservesAverage (size t) (cell h D B z α t) q L hL ↔ q=shadow a D B z α p t := by
  have hv : 0 < size t := mul_pos (by norm_num) (span_pos ht.1)
  have hh : ConservesAverage (size t) (cell h D B z α t) (shadow a D B z α p t) L hL :=
    ⟨mass_projection h ht D B z α,momentum_projection h ht D B z α,
      energy_projection h ht D B z α L hL⟩
  exact ⟨fun he => BuriedFV.unique_average L hL hv he hh,fun he => he.symm ▸ hh⟩

theorem erased (q : Cell) (hq : ConservesAverage (size t) (cell h D B z α t) q L hL) :
    heat (vel q) (autonomous q) i=0 ∧
      0 < heat (vel (value D B z (inlet h α 1) t (core a p t)))
        (autonomous (value D B z (inlet h α 1) t (core a p t))) i ∧
      0 < heat (vel (value D B z (middle h α 1) t (core a p t)))
        (autonomous (value D B z (middle h α 1) t (core a p t))) i := by
  rw [(unique_projection h ht D B z α L hL q).mp hq]
  have hh : 0 ≤ 1*core a p t := by
    unfold core
    have hp := Buried.high (strong h)
    have hl := Buried.lag_pos a ht.1
    positivity
  exact ⟨row_heat ..,(inlet_solves h ht α 1 (by norm_num) D B z L hL _).slip i,
    (core_solves h ht α 1 (by norm_num) D B z L hL _ hh).slip i⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.energy_diagonal
#print axioms Kasumi.Fan.mass_projection
#print axioms Kasumi.Fan.momentum_projection
#print axioms Kasumi.Fan.energy_projection
#print axioms Kasumi.Fan.unique_projection
#print axioms Kasumi.Fan.erased
