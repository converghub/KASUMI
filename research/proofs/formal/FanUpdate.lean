import FanSpatial

/-! A candidate for a fully implicit step must retain the common velocity even when its drag coefficient depends on all of its unknowns. The remaining thermal step is unique by positive graph dissipation. -/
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

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {U W T : Temp} {q r e : Cell} {δ : ℝ}
variable (ht' : 0 ≤ t) (hδ : 0 ≤ δ)

def thermalStep (a : Range) (t δ : ℝ) (U W T : Temp) :=
  ∀ i, W i-U i=δ*cooling a (t+δ) T i

theorem scale_damped {u v : Temp} {b c : ℝ} {k : I → I → ℝ}
    (hv : Damped a c b k u v) (he : ∀ i, u i=δ*v i) :
    Damped a (δ*c) (δ*b) k u u := by
  intro i
  linear_combination weight a i*he i+δ*hv i

include ht' hδ
theorem update_iff (hU : positive U) (hW : positive W) (hT : positive T) :
    ALEStep D B z L hL t δ (row a D B z t U) (row a D B z (t+δ) W) (row a D B z (t+δ) T) ↔
      thermalStep a t δ U W T := by
  have hu := add_nonneg ht' hδ
  have hm (i : I) : stock t (row a D B z t U) i=mass a i :=
    row_mass _ _ _ _ _ _ _ ht'
  have hn (i : I) : stock (t+δ) (row a D B z (t+δ) W) i=mass a i :=
    row_mass _ _ _ _ _ _ _ hu
  have he (i : I) :
      content L hL (t+δ) (row a D B z (t+δ) W) i-content L hL t (row a D B z t U) i =
        δ*energyRate D B z L hL (t+δ) (row a D B z (t+δ) T) i ↔
      W i-U i=δ*cooling a (t+δ) T i := by
    rw [content,content,row_total _ _ _ _ _ _ _ _ _ hW hu,row_total _ _ _ _ _ _ _ _ _ hU ht',
      row_energy_rate _ _ _ _ _ _ _ _ _ hT]
    unfold extensive size span
    constructor
    · intro hh
      apply mul_left_cancel₀ (mass_pos a i).ne'
      linear_combination hh
    intro hh
    linear_combination mass a i*hh
  constructor
  · exact fun hs i => (he i).mp (hs.total i)
  intro hs
  refine ⟨?_,?_,fun i => (he i).mpr (hs i)⟩
  · intro i
    rw [hn,hm,mass_flux,sub_self,mul_zero]
  intro i k
  rw [impulse,impulse,hn,hm,row_momentum_rate,mul_zero]
  exact sub_self _

theorem update_unique (hq : ALEStep D B z L hL t δ q r e) {r' : Cell}
    (hr : ALEStep D B z L hL t δ q r' e) : r=r' := by
  have hu : 0 < size (t+δ) := mul_pos (by norm_num) (span_pos (add_nonneg ht' hδ))
  apply BuriedFV.conserved_recovery L hL
  · intro i
    exact mul_left_cancel₀ hu.ne' (sub_left_injective ((hq.continuity i).trans
      (hr.continuity i).symm))
  · intro i k
    have he := sub_left_injective ((hq.momentum i k).trans
      (hr.momentum i k).symm)
    simp only [impulse,stock,mul_assoc] at he
    exact mul_left_cancel₀ hu.ne' he
  intro i
  exact mul_left_cancel₀ hu.ne' (sub_left_injective ((hq.total i).trans
    (hr.total i).symm))

theorem back_mechanics (hs : Back D B z L hL t δ (row a D B z t U) r) :
    Kinematics D B z a (t+δ) r := by
  have hm : massKnown a (t+δ) r := by
    intro i
    have he := hs.continuity i
    rw [mass_flux,mul_zero,sub_eq_zero] at he
    exact he.trans (row_mass _ _ _ _ _ _ _ ht')
  refine ⟨hm,matched_velocity D B z ?_⟩
  intro k
  have hh (i : I) :
      relative D B z r k i=δ*acceleration D B z L hL (t+δ) r k i := by
    have he := hs.momentum i k
    rw [impulse,impulse,hm i,stock,row_mass _ _ _ _ _ _ _ ht'] at he
    rw [relative,col,acceleration,hm i,←mul_div_assoc,eq_div_iff (mass_pos a i).ne']
    change mass a i*(r i).v k-mass a i*(![D,B,z] : V → ℝ) k=_ at he
    linear_combination he
  have hu := add_nonneg ht' hδ
  exact damped_only_zero (scale_damped (acceleration_damped D B z L hL hu hm k) hh)
    (mul_nonneg hδ (mul_nonneg (thin_pos _).le (bias_nonneg k)))
    (mul_nonneg hδ (span_pos hu).le) (auto_law _)

theorem backward_unique (hU : positive U) (hs : Back D B z L hL t δ (row a D B z t U) q)
    (hs' : Back D B z L hL t δ (row a D B z t U) r) : q=r := by
  have hu := add_nonneg ht' hδ
  have hq := reconstruct_row D B z hu (back_mechanics D B z L hL ht' hδ hs)
  have hr := reconstruct_row D B z hu (back_mechanics D B z L hL ht' hδ hs')
  rw [hq] at hs
  rw [hr] at hs'
  have h₁ := (update_iff D B z L hL ht' hδ hU (thermal_positive q) (thermal_positive q)).mp hs
  have h₂ := (update_iff D B z L hL ht' hδ hU (thermal_positive r) (thermal_positive r)).mp hs'
  rw [hq,hr]
  apply congrArg (row a D B z (t+δ))
  apply sub_eq_zero.mp
  refine damped_only_zero (scale_damped (δ:=δ) (thermal_difference a _ _ _) ?_)
    (mul_nonneg hδ (thin_pos _).le) (mul_nonneg hδ (span_pos hu).le) Buried.exchange_law
  intro i
  simp only [Pi.sub_apply]
  linear_combination h₁ i-h₂ i

end Kasumi.Fan
#print axioms Kasumi.Fan.scale_damped
#print axioms Kasumi.Fan.update_iff
#print axioms Kasumi.Fan.update_unique
#print axioms Kasumi.Fan.back_mechanics
#print axioms Kasumi.Fan.backward_unique
