import ImpactRiemann
import ImpactFan

/-! Reflection at an arbitrary monotone load. The two edge speeds coincide
for a compression or a missing wave. A zero amplitude has no heat source. -/
noncomputable section
namespace Kasumi.Impact

namespace Fluid

theorem at_zero (a : Fluid) :
    a.v 0 = 0 ∧ a.r 0 = 1 ∧ a.s 0 = a.c ∧ a.post 0 le_rfl = a := by
  have hv : a.v 0 = 0 := by simp [v]
  have hr : a.r 0 = 1 := by simp [r,(a.K_pos (le_refl 0)).ne']
  have hs := a.relative (le_refl 0)
  rw [mul_zero,zero_div,add_zero] at hs
  have h : a.s 0 / a.c = 1 := by nlinarith [div_pos (a.s_pos (le_refl 0)) a.c_pos]
  refine ⟨hv,hr,(div_eq_one_iff_eq a.c_pos.ne').mp h,?_⟩
  simp only [post,hr,mul_one,add_zero]

end Fluid

variable (i : Incident) (b : Load)

namespace Incident

def delta := i.star b - i.d
def rise := max 0 (i.delta b)
def velocity := b.v (i.star b)
def rear := i.v - i.post.s (i.rise b)
def tip := if i.delta b < 0 then Fan.tail i.post i.v (i.delta b) else i.rear b
def reflectWork := i.post.work (i.rise b)
def reflectHeat := i.post.heat (i.rise b)

theorem range : -i.post.P < i.delta b := i.domain (i.star_pos b).le

def out : Fluid :=
  if h : i.delta b < 0 then Fan.terminal i.post (i.delta b) (i.range b)
  else i.post.post (i.delta b) (le_of_not_gt h)

theorem out_p : (i.out b).p = i.a.p + i.star b := by
  unfold out
  split <;> change i.a.p + i.d + (i.star b - i.d) = _ <;> ring

theorem out_g : (i.out b).g = i.a.g := by unfold out; split <;> rfl

theorem positive : 0 < i.velocity b := b.positive (i.star_pos b)

theorem speed_shock (h : 0 ≤ i.delta b) :
    i.velocity b = i.v - i.post.v (i.delta b) := by
  rw [velocity,i.speed]
  exact congrArg (i.v - ·) (i.post.curve_compress h)

theorem speed_fan (h : i.delta b ≤ 0) :
    i.velocity b = Fan.uStar i.post i.v (i.delta b) := by
  rw [velocity,i.speed,←show i.delta b = i.star b - i.d from rfl,i.post.curve_expand h]
  rfl

theorem rear_fan (h : i.delta b < 0) : i.rear b = Fan.head i.post i.v := by
  rw [rear,rise,max_eq_left h.le,i.post.at_zero.2.2.1]
  rfl

theorem rear_order : i.rear b ≤ i.tip b ∧ i.tip b < i.velocity b := by
  by_cases h : i.delta b < 0
  · rw [tip,if_pos h,i.rear_fan b h,i.speed_fan b h.le]
    have q := Fan.ordered i.post i.v (i.range b) h
    exact ⟨q.1.le,q.2⟩
  rw [tip,if_neg h]
  have t := le_of_not_gt h
  refine ⟨le_refl _,?_⟩
  rw [rear,rise,max_eq_right t,i.speed_shock b t]
  exact sub_lt_sub_left (i.post.faster t) _

theorem return_speed : i.rear b < i.v := sub_lt_self _ (i.post.s_pos (le_max_left _ _))

theorem heats_iff : 0 < i.reflectHeat b ↔ i.Z < b.Z i.d := by
  have e : i.Z < b.Z i.d ↔ 0 < i.delta b := by
    rw [←not_le,←i.release b,not_le,delta,sub_pos]
  rw [e]
  unfold reflectHeat rise
  rcases le_or_gt (i.delta b) 0 with h|h
  · rw [max_eq_left h,i.post.heat_zero]
    simp [not_lt.mpr h]
  rw [max_eq_right h.le]
  exact iff_of_true (i.post.heat_pos h) h

theorem no_source (h : i.delta b ≤ 0) :
    i.reflectWork b = 0 ∧ i.reflectHeat b = 0 := by
  simp only [reflectWork,reflectHeat,rise,max_eq_left h,Fluid.work,Fluid.input,
    i.post.heat_zero,i.post.at_zero.1,mul_zero,sub_zero,and_self]

def transmit (a : Fluid) : Incident := ⟨a,i.star a.load,i.star_pos a.load⟩

theorem transmit_v (a : Fluid) : (i.transmit a).v = i.velocity a.load :=
  (a.load_v _).symm

theorem power (a : Solid.Material) :
    Solid.impedance a * i.velocity (Solid.load a) = i.star (Solid.load a) := by
  rw [velocity,Solid.load_v,mul_div_cancel₀ _ (Solid.impedance_pos a).ne']

end Incident

end Kasumi.Impact
#print axioms Kasumi.Impact.Fluid.at_zero
#print axioms Kasumi.Impact.Incident.range
#print axioms Kasumi.Impact.Incident.out_p
#print axioms Kasumi.Impact.Incident.out_g
#print axioms Kasumi.Impact.Incident.positive
#print axioms Kasumi.Impact.Incident.speed_shock
#print axioms Kasumi.Impact.Incident.speed_fan
#print axioms Kasumi.Impact.Incident.rear_fan
#print axioms Kasumi.Impact.Incident.rear_order
#print axioms Kasumi.Impact.Incident.return_speed
#print axioms Kasumi.Impact.Incident.heats_iff
#print axioms Kasumi.Impact.Incident.no_source
#print axioms Kasumi.Impact.Incident.transmit_v
#print axioms Kasumi.Impact.Incident.power
