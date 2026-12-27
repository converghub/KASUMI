import FanMix

/-! Only velocities and regular vorticity enter these section readings. The scalar selector is continuous, vanishes in a neighborhood of zero, and saturates at one. Singular contact vorticity is excluded. -/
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
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def selector (w : ℝ) := min 1 (max 0 (|w|-1/2))
def sensor (α t : ℝ) (q : I → State V) (ω : I → V → ℝ) :=
  (-ω 1 1/(α*thin t),2*((q 0).v 1-(q 1).v 1)*(ω 0 2-ω 1 2))
def readings (w : Field) (t x : ℝ) :=
  sensor α t (value D B z w t x) (ShearLift.curl (physical D B z w) t x)

theorem quiet_selector {d : ℝ} (hd : |d| ≤ 1/2) : selector d=0 := by
  rw [selector,max_eq_left (sub_nonpos.mpr hd),min_eq_right zero_le_one]

theorem strong_selector {d : ℝ} (hd : 3/2 ≤ |d|) : selector d=1 := by
  rw [selector,min_eq_left (le_max_of_le_right (by linarith only [hd]))]

theorem readings_form {w : Field} {x : ℝ} (hw : Local w t x) :
    readings D B z α w t x = (w.base.vx t x*thin t/(α*thin t),2*w.a t x*w.ax t x) := by
  change sensor α t _ (ShearLift.curl (patch D B z w) t x) = _
  rw [show ShearLift.curl (patch D B z w) t x =
      fun i => ![0,-(w.base.vx t x*thin t),s i*w.ax t x] from funext (curl D B z w t x hw)]
  simp [sensor,value,state,s]

theorem calibrated (R : ℝ) (ha : α≠0) (t : ℝ) : α*R*thin t/(α*thin t)=R := by
  have hp := thin_pos t
  field_simp
  ring

include h ht hr
theorem inlet_read (ha : α ≠ 0) (x : ℝ) :
    readings D B z α (inlet h α r) t x=(upstream p,0) := by
  rw [readings_form D B z α (inlet_local h ht α r hr x)]
  simp [inlet,still,lift,Buried.inlet,Buried.quiet,calibrated α _ ha]

theorem buffer_read (ha : α ≠ 0) (x : ℝ) :
    readings D B z α (buffer a p α r) t x=(guard a,0) := by
  rw [readings_form D B z α (buffer_local h ht α r hr x)]
  simp [buffer,still,lift,Buried.buffer,Buried.quiet,calibrated α _ ha]

omit h in
theorem outer_read (x : ℝ) :
    readings D B z α (outerLayer r) t x=(0,0) := by
  rw [readings_form D B z α (outer_local ht r hr x)]
  simp [outerLayer,lift,Buried.ambient]

theorem core_read (ha : α ≠ 0) (x : ℝ) (hx : 0 ≤ r*x) :
    readings D B z α (middle h α r) t x=(compressed p,grad a p (r*x)*r) := by
  rw [readings_form D B z α (middle_local h ht α r hr x hx)]
  have hs : 0 < hot a p t (r*x) := by linarith only [hot_floor h ht hx]
  have hu := sqrt_pos_of_pos hs
  simp only [middle,lift,Buried.middle,Buried.quiet,calibrated α _ ha,Prod.mk.injEq,true_and]
  rw [show (2:ℝ)*(r*√(hot a p t (r*x)))*(r*(grad a p (r*x)*r/(2*√(hot a p t (r*x))))) =
      r^2*((2*√(hot a p t (r*x)))*(grad a p (r*x)*r/(2*√(hot a p t (r*x))))) by ring,
      hr,one_mul,mul_div_cancel₀ _ (by positivity)]

end Kasumi.Fan
#print axioms Kasumi.Fan.quiet_selector
#print axioms Kasumi.Fan.strong_selector
#print axioms Kasumi.Fan.readings_form
#print axioms Kasumi.Fan.calibrated
#print axioms Kasumi.Fan.inlet_read
#print axioms Kasumi.Fan.buffer_read
#print axioms Kasumi.Fan.outer_read
#print axioms Kasumi.Fan.core_read
