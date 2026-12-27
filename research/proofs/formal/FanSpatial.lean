import FanCooling

/-! Existence and uniqueness of the spatially discrete trajectory among all admissible conservative paths with the given initial projected cell. Endpoint derivatives include the initial instant. -/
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

theorem row_stock (a : Range) (T : Temp) (hr : -(1:ℝ)/2<t) :
    stock t (row a D B z t T) i=mass a i := by
  simp only [stock,row,size,mass]
  linear_combination 4*j i*BuriedFV.density a*stock_unclip t hr

theorem exact_stock (a : Range) (ht : 0 ≤ t) :
    HasDerivAt (fun s => stock s (exactCell a D B z α s) i) 0 t := by
  apply (hasDerivAt_const t (mass a i)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show -(1:ℝ)/2<t by linarith)] with r hr
  exact row_stock D B z i a _ hr

theorem exact_content (a : Range) (ht : 0 ≤ t) :
    HasDerivAt (fun s => content L hL s (exactCell a D B z α s) i)
      (mass a i * cooling a t (exactT a α t) i + 4*L i) t := by
  have hd := exact_deriv α i a ht
  apply (((hd.add_const (kinetic D B z)).const_mul (mass a i)).add
    ((geometric t).mul_const (L i))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show -(1:ℝ)/2<t by linarith),
    hd.continuousAt.eventually (lt_mem_nhds (exact_positive α a ht i))] with r hr hp
  change 0 < exactT a α r i at hp
  simp only [content_identity,exactCell,row_stock D B z i a _ hr]
  have he : temperatureOf (row a D B z r (exactT a α r)) i=exactT a α r i := by
    unfold temperatureOf
    simp only [row,if_pos hp]
    exact mul_div_cancel_left₀ _ (row a D B z r (exactT a α r) i).density.ne'
  rw [he]
  norm_num [EulerRay.kinetic,vel,row,Fin.sum_univ_three,kinetic]

theorem spatial_solves (a : Range) (ht : 0 ≤ t) :
    ALEAt D B z L hL (exactCell a D B z α) t := by
  constructor
  · intro i
    rw [mass_flux]
    exact exact_stock D B z α i a ht
  · intro i k
    rw [exactCell,row_momentum_rate]
    simpa only [impulse,exactCell,row,zero_mul] using
      (exact_stock D B z α i a ht).mul_const ((![D,B,z] : V → ℝ) k)
  intro i
  rw [exactCell,row_energy_rate _ _ _ _ _ _ _ _ _ (exact_positive α a ht)]
  exact exact_content D B z α L hL i a ht

theorem initial_temp (a : Range) :
    temperatureOf (initialRow a D B z α)=initialT a α := by
  rw [←BuriedFV.sameTemp (fun _ => 0) (fun _ => le_rfl),initialRow,
    row_temp _ _ _ _ _ _ _ _ (initial_positive α a)]

variable {q : ℝ → Cell}
theorem spatial_unique (h₀ : q 0=initialRow a D B z α) (ht : 0 ≤ t)
    (he : ∀ u ∈ Icc 0 t, ALEAt D B z L hL q u) : q t=exactCell a D B z α t := by
  have hm (u : ℝ) (hu : u ∈ Icc 0 t) : Kinematics D B z a u (q u) :=
    mechanics_fixed D B z α L hL h₀ hu.1 (fun r hr => he r ⟨hr.1,hr.2.trans hu.2⟩)
  rw [reconstruct_row D B z ht (hm t ⟨ht,le_rfl⟩),exactCell]
  apply congrArg (row a D B z t)
  apply sub_eq_zero.mp
  apply damped_unique (a:=a) (f:=fun u => temperatureOf (q u)-exactT a α u)
    (c:=thin) (b:=span) (K:=fun _ => Buried.mix) ht
  · rw [h₀,initial_temp,exact_zero,sub_self]
  intro u hu
  exact ⟨(thin_pos u).le,(span_pos hu.1).le,Buried.exchange_law,_,thermal_difference _ _ _ _,
    fun i => (cell_deriv D B z L hL i hu.1 (hm u hu) (he u hu)).sub
      (exact_deriv α i a hu.1)⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.row_stock
#print axioms Kasumi.Fan.exact_stock
#print axioms Kasumi.Fan.exact_content
#print axioms Kasumi.Fan.spatial_solves
#print axioms Kasumi.Fan.initial_temp
#print axioms Kasumi.Fan.spatial_unique
