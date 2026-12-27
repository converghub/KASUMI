import Wave3D
import SlipHeat

/-! A pair of unresolved compressive fronts. The exterior state, physics and observation window depend only on the common pressure range. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

structure Range where
  lo : ℝ
  hi : ℝ
  strong : 1 < lo
  valid : lo ≤ hi

def Admits (a : Range) (p : ℝ) := p ∈ Icc a.lo a.hi
def guard (a : Range) := 4*(1+a.hi)
def speed (p : ℝ) := (p+3)/(2*(p-1))
def upstream (p : ℝ) := 2*(p-1)^2/(3*p+1)
def compressed (p : ℝ) := 2*(p-1)^2/(p+3)
def rate (p : ℝ) := (p-1)^2/(p+3)
def window (a : Range) := 1/(32*(1+speed a.lo))
def lag (a : Range) (t : ℝ) := window a+t/2
def core (a : Range) (p t : ℝ) := 2*speed p*lag a t
def width (a : Range) (p : ℝ) :=
  (guard a/4-(guard a-compressed p)*core a p 0)/(guard a-upstream p)
def meet (a : Range) (p t : ℝ) := core a p 0+width a p-t
def outer (t : ℝ) := 1-t
def load (a : Range) := 3*guard a/4

variable {a : Range} {p q : ℝ}
theorem strong (h : Admits a p) : 1 < p := a.strong.trans_le h.1
theorem positive (h : Admits a p) : 0 < p := zero_lt_one.trans (strong h)
theorem guard_pos (a : Range) : 0 < guard a := by
  have hx := a.strong.trans_le a.valid
  unfold guard
  linarith
theorem high (hp : 1 < p) : 0 < speed p :=
  div_pos (by linarith) (mul_pos (by norm_num) (sub_pos.mpr hp))
theorem fast (hp : 1 < p) : speed p = 1/2+2/(p-1) := by
  have hh := sub_pos.mpr hp
  unfold speed
  field_simp
  ring
theorem fastest (h : Admits a p) : speed p ≤ speed a.lo := by
  rw [fast (strong h),fast a.strong]
  rw [add_le_add_iff_left]
  exact div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (sub_pos.mpr a.strong)
    (sub_le_sub_right h.1 _)
theorem window_pos (a : Range) : 0 < window a := by
  have hv := high a.strong
  unfold window
  positivity
theorem horizon (a : Range) : (1+speed a.lo)*window a = 1/32 := by
  have hv := high a.strong
  unfold window
  field_simp
  ring
theorem window_lt (a : Range) : window a < 1/32 := by
  linarith only [horizon a,mul_pos (high a.strong) (window_pos a)]
theorem rho_pre (hp : 1 < p) : 0 < upstream p :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hp))) (by linarith)
theorem compression (hp : 1 < p) : upstream p < compressed p := by
  exact div_lt_div_of_pos_left
    (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hp))) (by linarith) (by linarith)
theorem rho_post (hp : 1 < p) : 0 < compressed p :=
  (rho_pre hp).trans (compression hp)
theorem spare (h : Admits a p) : compressed p < guard a/2 := by
  rw [compressed,lt_div_iff₀ (by norm_num)]
  have hh : 0 < p+3 := by linarith only [strong h]
  have hb : 2*(p-1)^2/(p+3) < 2*p := (div_lt_iff₀ hh).mpr (by linarith only [strong h])
  unfold guard
  linarith only [hb,h.2]

end Kasumi.Buried
#print axioms Kasumi.Buried.strong
#print axioms Kasumi.Buried.positive
#print axioms Kasumi.Buried.guard_pos
#print axioms Kasumi.Buried.high
#print axioms Kasumi.Buried.fast
#print axioms Kasumi.Buried.fastest
#print axioms Kasumi.Buried.window_pos
#print axioms Kasumi.Buried.horizon
#print axioms Kasumi.Buried.window_lt
#print axioms Kasumi.Buried.rho_pre
#print axioms Kasumi.Buried.compression
#print axioms Kasumi.Buried.rho_post
#print axioms Kasumi.Buried.spare
