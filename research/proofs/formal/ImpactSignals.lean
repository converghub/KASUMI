import ImpactChannel

/-! Tangential profiles follow a material label. It is rescaled by
the density ratio each time a compression or expansion passes. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge

def path (x t s : ℝ) : Line := ⟨x-s*t,s⟩

theorem path_pos (x t s v : ℝ) : pos (path x t s) v = x+s*(v-t) := by
  unfold pos path
  dsimp only
  ring

def signal (f : ℝ → ℝ) (x t k u : ℝ) : Scalar :=
  fun z => f (k*(z 1-x-u*(z 0-t)))

def amplify (f : ℝ → ℝ) (k : ℝ) : ℝ → ℝ := fun y => f (k*y)

theorem scaled_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (k : ℝ) :
    ContDiff ℝ 2 (amplify f k) := hf.comp (contDiff_const.mul contDiff_id)

theorem signal_transport {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x t k u : ℝ) :
    Pulse.Carried u (signal f x t k u) := by
  let g (y : ℝ) := f (y-k*(x-u*t))
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_id.sub contDiff_const)
  have e : signal f x t k u = Pulse.pulse g k u 0 := by
    funext z
    unfold signal Pulse.pulse g
    congr 1
    ring
  rw [e]
  exact Pulse.carried g hg k u 0

theorem signal_meet (f : ℝ → ℝ) {x t r s U V : ℝ} {z : X}
    (h : r*(s-V) = s-U) (hz : z 1 = Wedge.pos (path x t s) (z 0)) :
    signal f x t r V z = signal f x t 1 U z := by
  unfold signal
  rw [hz,path_pos]
  congr 1
  linear_combination (z 0-t)*h

variable (i : Incident) (b : Load) (f : ℝ → ℝ) (x t : ℝ)

namespace Incident

def before : Body :=
  Pulse.branch i.post i.v (signal f x t 1 i.v)

def after : Body :=
  Pulse.branch (i.out b) (i.velocity b) (signal f x t ((i.out b).ρ/i.post.ρ) (i.velocity b))

def incoming : Body :=
  Pulse.branch i.a 0 (signal f x t 1 0)

def amplify (f : ℝ → ℝ) := Impact.amplify f (i.a.r i.d)

theorem before_layer (hf : ContDiff ℝ 2 f) :
    Layer (i.before f x t) i.post.ρ i.v (i.a.p+i.d) (signal f x t 1 i.v) :=
  Pulse.branch_layer i.post (signal_transport hf x t 1 i.v)

theorem before_smooth (hf : ContDiff ℝ 2 f) : Smooth (i.before f x t) :=
  fluid_smooth _ (signal_transport hf _ _ _ _)

theorem after_layer (hf : ContDiff ℝ 2 f) :
    Layer (i.after b f x t) (i.out b).ρ (i.velocity b) (i.a.p+i.star b)
      (signal f x t ((i.out b).ρ/i.post.ρ) (i.velocity b)) := by
  rw [←i.out_p]
  exact Pulse.branch_layer _ (signal_transport hf _ _ _ _)

theorem after_smooth (hf : ContDiff ℝ 2 f) : Smooth (i.after b f x t) :=
  fluid_smooth _ (signal_transport hf _ _ _ _)

theorem incoming_layer (hf : ContDiff ℝ 2 f) :
    Layer (i.incoming f x t) i.a.ρ 0 i.a.p (signal f x t 1 0) :=
  Pulse.branch_layer _ (signal_transport hf _ _ _ _)

theorem incoming_smooth (hf : ContDiff ℝ 2 f) : Smooth (i.incoming f x t) :=
  fluid_smooth _ (signal_transport hf _ _ _ _)

theorem prograde {z : X} (hz : z 1 = Wedge.pos (path x t i.s) (z 0)) :
    let l := i.before (i.amplify f) x t
    let r := i.incoming f x t
    Transfer l r i.s (i.a.work i.d) (i.a.heat i.d) z ∧
      Seam.Joint l r z axis i.s (i.a.work i.d) (i.a.heat i.d) 0 := by
  have e : signal (i.amplify f) x t 1 i.v z = signal f x t 1 0 z := by
    have h : i.a.r i.d * (i.s - i.v) = i.s - 0 := by
      rw [sub_zero]; exact i.a.mass i.strong.le
    simpa only [signal,amplify,Impact.amplify,one_mul] using signal_meet f h hz
  have hl := Pulse.branch_gas i.post i.v (signal (i.amplify f) x t 1 i.v) z
  rw [e] at hl
  have h := i.a.right_front i.strong 0 (signal f x t 1 0 z)
  simp only [zero_add] at h
  exact h.transfer hl (Pulse.branch_gas i.a 0 (signal f x t 1 0) z)

theorem after_shock (hn : 0 ≤ i.delta b) :
    i.after b f x t = Pulse.branch (i.post.post (i.delta b) hn) (i.v-i.post.v (i.delta b))
      (signal f x t (i.post.r (i.delta b)) (i.v-i.post.v (i.delta b))) := by
  have h : i.out b = i.post.post (i.delta b) hn := dif_neg (not_lt.mpr hn)
  have e : (i.out b).ρ / i.post.ρ = i.post.r (i.delta b) := by
    rw [h]
    exact mul_div_cancel_left₀ _ i.post.density.ne'
  rw [after,e,h,i.speed_shock b hn]

theorem after_match (hn : i.delta b = 0) : i.after b f x t = i.before f x t := by
  rw [i.after_shock b f x t hn.ge]
  have h : i.post.post (i.delta b) hn.ge = i.post := by
    generalize i.delta b = y at hn ⊢
    subst y
    exact i.post.at_zero.2.2.2
  rw [h,hn,i.post.at_zero.1,i.post.at_zero.2.1,sub_zero]
  rfl

theorem backwards {z : X} (hn : 0 ≤ i.delta b)
    (hz : z 1 = Wedge.pos (path x t (i.rear b)) (z 0)) :
    Transfer (i.before f x t) (i.after b f x t) (i.rear b) (i.reflectWork b)
      (i.reflectHeat b) z ∧
    Seam.Joint (i.before f x t) (i.after b f x t) z axis (i.rear b)
      (i.reflectWork b) (i.reflectHeat b) 0 := by
  rcases hn.eq_or_lt with hn|hn
  · rw [i.after_match b f x t hn.symm,(i.no_source b hn.ge).1,(i.no_source b hn.ge).2]
    exact ⟨flat _ _ _,Seam.Joint.pass rfl rfl⟩
  have h : i.post.r (i.delta b) * (i.rear b - (i.v - i.post.v (i.delta b))) =
      i.rear b - i.v := by
    rw [rear,rise,max_eq_right hn.le]
    linear_combination -i.post.mass hn.le
  have hr := Pulse.branch_gas (i.post.post (i.delta b) hn.le)
    (i.v - i.post.v (i.delta b))
    (signal f x t (i.post.r (i.delta b)) (i.v - i.post.v (i.delta b))) z
  rw [signal_meet f h hz] at hr
  rw [i.after_shock b f x t hn.le,rear,reflectWork,reflectHeat,rise,max_eq_right hn.le]
  exact (i.post.left_front hn i.v (signal f x t 1 i.v z)).transfer
    (Pulse.branch_gas i.post i.v (signal f x t 1 i.v) z) hr

end Incident

end Kasumi.Impact
#print axioms Kasumi.Impact.path_pos
#print axioms Kasumi.Impact.scaled_smooth
#print axioms Kasumi.Impact.signal_transport
#print axioms Kasumi.Impact.signal_meet
#print axioms Kasumi.Impact.Incident.before_layer
#print axioms Kasumi.Impact.Incident.before_smooth
#print axioms Kasumi.Impact.Incident.after_layer
#print axioms Kasumi.Impact.Incident.after_smooth
#print axioms Kasumi.Impact.Incident.incoming_layer
#print axioms Kasumi.Impact.Incident.incoming_smooth
#print axioms Kasumi.Impact.Incident.prograde
#print axioms Kasumi.Impact.Incident.after_shock
#print axioms Kasumi.Impact.Incident.after_match
#print axioms Kasumi.Impact.Incident.backwards
