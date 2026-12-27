import FanDamping

/-! Arbitrary admissible paths satisfying the conservative finite-volume equations retain their initial phase masses and velocities. The argument permits the nonlinear drag coefficient to vary with the candidate path. -/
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

def relative (q : Cell) (k : V) : Temp := fun i => col q k i-(![D,B,z] : V → ℝ) k
def massKnown (a : Range) (t : ℝ) (q : Cell) := ∀ i, stock t q i=mass a i
def acceleration (t : ℝ) (q : Cell) (k : V) : Temp :=
  fun i => momRate D B z L hL t q i k/stock t q i

theorem mass_pos (a : Range) (i : I) : 0 < mass a i := by
  have h := weight_pos a i
  unfold weight at h
  unfold mass
  linarith only [h]

theorem matched_velocity {q : Cell} (hq : ∀ k, relative D B z q k=0) :
    ∀ i, (q i).v=(![D,B,z] : V → ℝ) := by
  intro i
  funext k
  exact sub_eq_zero.mp (congrFun (hq k) i)

theorem acceleration_damped {q : Cell} (ht : 0 ≤ t) (hm : massKnown a t q) (k : V) :
    Damped a (thin t*bias k) (span t) (autonomous q)
      (relative D B z q k) (acceleration D B z L hL t q k) := by
  intro i
  rw [acceleration,hm i,momentum_flux,density_from_mass i ht (hm i)]
  unfold relative
  rw [BuriedFV.lap_centre]
  unfold col size
  change weight a i * (_ / (4*j i*BuriedFV.density a))=_
  have hj := SlipShock.j_pos i
  have hρ := BuriedFV.density_pos a
  unfold weight
  field_simp
  ring

variable {q : ℝ → Cell}
theorem velocity_deriv (ht : 0 ≤ t) (he : ALEAt D B z L hL q t) (k : V) :
    HasDerivAt (fun r => (q r i).v k) (acceleration D B z L hL t (q t) k i) t := by
  have hs := he.continuity i
  rw [mass_flux] at hs
  have hp := stock_positive i (q t) ht
  have hv := (he.momentum i k).div hs hp.ne'
  simp only [mul_zero,sub_zero] at hv
  rw [show momRate D B z L hL t (q t) i k * stock t (q t) i / (stock t (q t) i)^2 =
      acceleration D B z L hL t (q t) k i by unfold acceleration;field_simp;ring] at hv
  apply hv.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show -(1:ℝ)/2 < t by linarith only [ht])] with u hu
  have hr : 0 < stock u (q u) i :=
    mul_pos (show 0 < size u by unfold size span;linarith only [hu]) (q u i).density
  exact (mul_div_cancel_left₀ _ hr.ne').symm

variable (h₀ : q 0=initialRow a D B z α) (ht' : 0 ≤ t)
  (he : ∀ r ∈ Icc 0 t, ALEAt D B z L hL q r)

include h₀ ht' he
theorem mass_fixed : massKnown a t (q t) := by
  intro i
  rw [PhaseODE.constant_ends (f:=fun u => stock u (q u) i) ht'
    (by intro r hr;simpa only [mass_flux] using (he r hr).continuity i),h₀]
  exact row_mass _ _ _ _ _ _ _ le_rfl

theorem mechanics_fixed : Kinematics D B z a t (q t) := by
  refine ⟨mass_fixed D B z α L hL h₀ ht' he,matched_velocity D B z ?_⟩
  intro k
  apply damped_unique (a:=a) (f:=fun u => relative D B z (q u) k)
    (c:=fun u => thin u*bias k) (b:=span) (K:=fun u => autonomous (q u)) ht'
  · rw [h₀]
    funext i
    simp [relative,col,initialRow,row]
  intro r hr
  have hm := mass_fixed D B z α L hL h₀ hr.1 (fun u hu => he u ⟨hu.1,hu.2.trans hr.2⟩)
  exact ⟨mul_nonneg (thin_pos r).le (bias_nonneg k),(span_pos hr.1).le,auto_law _,
    acceleration D B z L hL r (q r) k,acceleration_damped D B z L hL hr.1 hm k,
    fun i => (velocity_deriv D B z L hL i hr.1 (he r hr) k).sub_const _⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.mass_pos
#print axioms Kasumi.Fan.matched_velocity
#print axioms Kasumi.Fan.acceleration_damped
#print axioms Kasumi.Fan.velocity_deriv
#print axioms Kasumi.Fan.mass_fixed
#print axioms Kasumi.Fan.mechanics_fixed
