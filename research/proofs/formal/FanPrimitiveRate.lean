import FanRelative

/-! The thermal ODE is recovered from the full conservative energy equation. No temperature equation is imposed on a competing finite-volume path. -/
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

theorem geometric (t : ℝ) : HasDerivAt size 4 t := by
  simpa only [mul_one] using (((hasDerivAt_id' t).const_add 1).const_mul 4)

theorem static_flux {q : Cell} (ht : 0 ≤ t) (hm : Kinematics D B z a t q) (k : V) :
    acceleration D B z L hL t q k i=0 := by
  rw [reconstruct_row D B z ht hm,acceleration,row_momentum_rate,zero_div]

theorem thermal_rate {q : Cell} (ht : 0 ≤ t) (hm : Kinematics D B z a t q) :
    energyRate D B z L hL t q i=mass a i*cooling a t (temperatureOf q) i +4*L i := by
  nth_rw 1 [reconstruct_row D B z ht hm]
  exact row_energy_rate _ _ _ _ _ _ _ _ _ (thermal_positive q)

variable {q : ℝ → Cell}
variable (hr : 0 ≤ t) (hm : Kinematics D B z a t (q t)) (he : ALEAt D B z L hL q t)

include hr hm he
theorem frozen_deriv :
    HasDerivAt (fun s => EulerRay.kinetic (vel (q s) i)) 0 t := by
  have h (k : V) : HasDerivAt (fun s => (q s i).v k) 0 t := by
    rw [←static_flux D B z L hL i hr hm k]
    exact velocity_deriv D B z L hL i hr he k
  simpa only [EulerRay.kinetic,vel,mul_zero,sum_const_zero,zero_div] using
    (HasDerivAt.sum (u:=univ) fun k _ => (h k).pow 2).div_const (2:ℝ)

theorem cell_deriv :
    HasDerivAt (fun s => temperatureOf (q s) i) (cooling a t (temperatureOf (q t)) i) t := by
  have hs := he.continuity i
  rw [mass_flux] at hs
  have hp := stock_positive i (q t) hr
  have hd := (((he.total i).sub ((geometric t).mul_const (L i))).div hs hp.ne').sub
    (frozen_deriv D B z L hL i hr hm he)
  rw [thermal_rate D B z L hL i hr hm,hm.1 i] at hd
  simp only [mul_zero,sub_zero,add_sub_cancel_right] at hd
  have hv : mass a i*cooling a t (temperatureOf (q t)) i*mass a i/mass a i^2 =
      cooling a t (temperatureOf (q t)) i := by
    have hw := mass_pos a i
    field_simp
    ring
  rw [hv] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show -(1:ℝ)/2 < t by linarith only [hr])] with u hu
  have hs' : 0 < stock u (q u) i :=
    mul_pos (show 0 < size u by unfold size span;linarith only [hu]) (q u i).density
  simp only [content_identity,add_sub_cancel_right,mul_div_cancel_left₀ _ hs'.ne']

end Kasumi.Fan
#print axioms Kasumi.Fan.geometric
#print axioms Kasumi.Fan.static_flux
#print axioms Kasumi.Fan.thermal_rate
#print axioms Kasumi.Fan.frozen_deriv
#print axioms Kasumi.Fan.cell_deriv
