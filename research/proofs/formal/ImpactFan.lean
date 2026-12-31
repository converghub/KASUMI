import ImpactFanDynamics
import ImpactFanEnds

/-! Exact gluing to constant states at both fan edges. The flux statements
hold componentwise in space-time. No bound on the transverse velocity or on
the laboratory-frame speed of either edge is imposed. -/
noncomputable section
namespace Kasumi.Impact.Fan
open Coupled

structure Match (l r : Body) (z : X) : Prop where
  state : Seam.state l z = Seam.state r z
  energy : l.e z = r.e z
  pressure : l.p z = r.p z
  temperature : l.θ z = r.θ z

variable {l r : Body} {z : X}

theorem currents (h : Match l r z) (k : Slot) :
    mass l k z = mass r k z ∧ (∀ i, momentum l i k z = momentum r i k z) ∧
    total l k z = total r k z ∧ thermal l k z = thermal r k z := by
  have hr : l.ρ z = r.ρ z := congrArg Contact.Trace.ρ h.state
  have hv : l.v z = r.v z := congrArg Contact.Trace.v h.state
  have hs : stress l z = stress r z := congrArg Contact.Trace.σ h.state
  have hq : l.q z = r.q z := congrArg Contact.Trace.q h.state
  have he : l.e z + l.W (l.F z) = r.e z + r.W (r.F z) := congrArg Contact.Trace.e h.state
  rw [h.energy] at he
  simp only [total,thermal,momentum,mass,traction,kinetic,hr,hv,hs,hq,h.energy,
    add_left_cancel he,and_self,implies_true]

theorem pass (h : Match l r z) (s : ℝ) :
    JumpAt l r s z ∧ through (thermal l) s z = through (thermal r) s z ∧
      Seam.Joint l r z axis s 0 0 0 := by
  obtain ⟨hm₀,hp₀,he₀,hu₀⟩ := currents h 0
  obtain ⟨hm₁,hp₁,he₁,hu₁⟩ := currents h 1
  refine ⟨⟨?_,fun i => ?_,?_⟩,?_,Seam.Joint.pass h.state h.energy⟩ <;>
    simp only [through,hm₀,hp₀,he₀,hu₀,hm₁,hp₁,he₁,hu₁]

variable (a : Fluid) (u w x t : ℝ) {d : ℝ}

def uniform := Pulse.body a.g a.ρ a.P u (fun _ => w)

theorem uniform_layer : Layer (uniform a u w) a.ρ u a.p (fun _ => w) := by
  have h : Pulse.Carried u (fun _ => w) := by
    refine ⟨contDiff_const,fun y => ?_,fun y => ?_⟩ <;> simp [dx]
  have q := Pulse.layer a.g a.density a.P_pos h
  rw [show a.P - a.g.pInf = a.p by rw [Fluid.P,add_sub_cancel_right]] at q
  exact q

theorem xi_eq (ht : t < z 0) {s : ℝ} (hz : z 1 = x + s * (z 0 - t)) :
    xi x t z = s := by
  rw [xi,hz,add_sub_cancel_left,mul_div_cancel_right₀ _ (sub_pos.mpr ht).ne']

theorem head_match (hz : xi x t z = head a u) :
    Match (uniform a u w) (body a u w x t) z := by
  obtain ⟨_,hv,hr,hP⟩ := head_values a u
  have hs : stress (uniform a u w) z = stress (body a u w x t) z := by
    funext i j
    rw [uniform,Pulse.stress_eq,stress_eq]
    simp only [body,hz,hP]
  constructor
  · rw [Seam.state,Seam.state,hs]
    simp only [uniform,Pulse.body,body,e,hz,hv,hr,hP]
  all_goals simp only [uniform,Pulse.body,body,e,hz,hv,hr,hP]

theorem tail_match (hd : -a.P < d) (hz : xi x t z = tail a u d) :
    Match (body a u w x t) (uniform (terminal a d hd) (uStar a u d) w) z := by
  obtain ⟨hv,hr,hP⟩ := tail_values a u hd
  have hs : stress (body a u w x t) z = stress (uniform (terminal a d hd) (uStar a u d) w) z := by
    funext i j
    rw [uniform,Pulse.stress_eq,stress_eq,terminal_P]
    simp only [body,terminal,hz,hP]
  constructor
  · rw [Seam.state,Seam.state,hs]
    simp only [uniform,Pulse.body,body,e,hz,hv,hr,hP,terminal,Fluid.P,add_right_comm a.p a.g.pInf d]
  all_goals
    simp only [uniform,Pulse.body,body,e,hz,hv,hr,hP,terminal,Fluid.P,add_right_comm a.p a.g.pInf d]

theorem head_seam (ht : t < z 0) (hz : z 1 = x + head a u * (z 0 - t)) :
    JumpAt (uniform a u w) (body a u w x t) (head a u) z ∧
    through (thermal (uniform a u w)) (head a u) z =
      through (thermal (body a u w x t)) (head a u) z ∧
    Seam.Joint (uniform a u w) (body a u w x t) z axis (head a u) 0 0 0 :=
  pass (head_match a u w x t (xi_eq x t ht hz)) _

theorem tail_seam (hd : -a.P < d) (ht : t < z 0) (hz : z 1 = x + tail a u d * (z 0 - t)) :
    let b := uniform (terminal a d hd) (uStar a u d) w
    JumpAt (body a u w x t) b (tail a u d) z ∧
    through (thermal (body a u w x t)) (tail a u d) z = through (thermal b) (tail a u d) z ∧
    Seam.Joint (body a u w x t) b z axis (tail a u d) 0 0 0 :=
  pass (tail_match a u w x t hd (xi_eq x t ht hz)) _

theorem fan_equations (hd : -a.P < d) (ht : t < z 0)
    (hz : z 1 ≤ x + tail a u d * (z 0 - t)) :
    Equations (body a u w x t) z 0 0 :=
  equations a u w x t ht (C_pos a u hd ((div_le_iff₀ (sub_pos.mpr ht)).mpr (by linarith)))

theorem release (hd : -a.P < d) (hn : d < 0) :
    head a u < tail a u d ∧ tail a u d < uStar a u d ∧
    Layer (uniform a u w) a.ρ u a.p (fun _ => w) ∧
    Layer (uniform (terminal a d hd) (uStar a u d) w) (rhoStar a d) (uStar a u d)
      (a.p + d) (fun _ => w) ∧
    ∀ y : X, t < y 0 → xi x t y ∈ Set.Icc (head a u) (tail a u d) →
      Equations (body a u w x t) y 0 0 ∧ 0 < (body a u w x t).θ y ∧
      divergence (thermal (body a u w x t)) y =
        -(body a u w x t).p y * (slope a / (y 0 - t)) ∧
      viscosity (body a u w x t) y = 0 ∧
      (body a u w x t).ρ y * jac ((body a u w x t).F y) = a.ρ := by
  obtain ⟨ho,hu⟩ := ordered a u hd hn
  refine ⟨ho,hu,uniform_layer a u w,uniform_layer (terminal a d hd) (uStar a u d) w,
    fun y ht hy => ?_⟩
  have hc := C_pos a u hd hy.2
  exact ⟨equations a u w x t ht hc,temperature a u w x t hc,
    (thermal_work a u w x t ht hc).trans (work a u w x t ht),
    viscosity_zero a u w x t y,(volume a u w x t hc).2⟩

/- The constant body supplied by Pulse uses its own identity reference.
For a common upstream reference density R, we can keep the deformation
itself continuous as well as all the physical traces. -/
def plateau (R : ℝ) : Body :=
  { uniform a u w with F := fun _ i j => if i = 0 ∧ j = 0 then R / a.ρ else eye i j }

theorem plateau_stress (R : ℝ) (z : X) :
    stress (plateau a u w R) z = stress (uniform a u w) z := by
  funext i j
  simp [stress,plateau,uniform,Pulse.body,elastic]

theorem plateau_layer (R : ℝ) : Layer (plateau a u w R) a.ρ u a.p (fun _ => w) := by
  have h := uniform_layer a u w
  have hq (z : X) : Match (plateau a u w R) (uniform a u w) z :=
    ⟨by rw [Seam.state,Seam.state,plateau_stress]; rfl,rfl,rfl,rfl⟩
  have hm : mass (plateau a u w R) = mass (uniform a u w) := rfl
  have hp (i : Axis) : momentum (plateau a u w R) i = momentum (uniform a u w) i :=
    funext fun k => funext fun y => (currents (hq y) k).2.1 i
  have he : total (plateau a u w R) = total (uniform a u w) :=
    funext fun k => funext fun y => (currents (hq y) k).2.2.1
  refine ⟨fun y => ?_,h.density,h.velocity,fun y i => ?_,h.insulated,h.work,h.visc⟩
  · have q := h.equations y
    refine ⟨⟨potential_zero,q.velocity,fun i j => ?_,q.m,?_,q.u,?_⟩,
      a.density,le_rfl,le_rfl,q.continuity,?_,?_,?_⟩
    · exact differentiableAt_const _
    · intro i k
      rw [hp]
      exact q.p i k
    · rw [he]
      exact q.e
    · intro i
      rw [hp]
      exact q.impulse i
    · rw [he]
      exact q.energy
    · simp [advect,dF,stretch,grad,plateau,uniform,Pulse.body,dx]
  · rw [plateau_stress,h.normal]

theorem head_F (hz : xi x t z = head a u) :
    (uniform a u w).F z = (body a u w x t).F z := by
  funext i j
  have hr := (head_values a u).2.2.1
  simp only [uniform,Pulse.body,body,scale,hz,hr,div_self a.density.ne']
  by_cases h : i = 0 ∧ j = 0
  · simp [h.1,h.2,eye,dx]
  · simp [h,dx]

theorem tail_F (hd : -a.P < d) (hz : xi x t z = tail a u d) :
    let b := plateau (terminal a d hd) (uStar a u d) w a.ρ
    (body a u w x t).F z = b.F z ∧ Match (body a u w x t) b z := by
  have h := tail_match a u w x t hd hz
  refine ⟨?_,⟨?_,h.energy,h.pressure,h.temperature⟩⟩
  · have hr := (tail_values a u hd).2.1
    simp only [plateau,body,scale,hz,hr,terminal]
  · rw [h.state,Seam.state,Seam.state,plateau_stress]
    rfl

theorem work_negative (ht : t < z 0) (hc : 0 < C a u (xi x t z))
    (hp : 0 < (body a u w x t).p z) :
    divergence (thermal (body a u w x t)) z < 0 := by
  rw [thermal_work a u w x t ht hc,work a u w x t ht]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (div_pos (slope_pos a) (sub_pos.mpr ht))

theorem entropy_balance (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    divergence (fun k y => mass (body a u w x t) k y *
      (a.g.cv * (Real.log (P a u (xi x t y)) - a.g.γ * Real.log (rho a u (xi x t y))))) z = 0 := by
  have h : HasDerivAt (fun s => a.g.cv * (Real.log (P a u s) - a.g.γ * Real.log (rho a u s)))
      0 (xi x t z) := by
    apply (hasDerivAt_const (xi x t z) (a.g.cv *
      (Real.log a.P - a.g.γ * Real.log a.ρ))).congr_of_eventuallyEq
    exact ((C_deriv a u (xi x t z)).continuousAt.eventually (eventually_gt_nhds hc)).mono
      fun _ hy => congrArg (a.g.cv * ·) (isentropic a u hy)
  rw [advected a u w x t ht hc h,mul_zero,zero_div]

end Kasumi.Impact.Fan
#print axioms Kasumi.Impact.Fan.currents
#print axioms Kasumi.Impact.Fan.pass
#print axioms Kasumi.Impact.Fan.uniform_layer
#print axioms Kasumi.Impact.Fan.xi_eq
#print axioms Kasumi.Impact.Fan.head_match
#print axioms Kasumi.Impact.Fan.tail_match
#print axioms Kasumi.Impact.Fan.head_seam
#print axioms Kasumi.Impact.Fan.tail_seam
#print axioms Kasumi.Impact.Fan.fan_equations
#print axioms Kasumi.Impact.Fan.release
#print axioms Kasumi.Impact.Fan.plateau_stress
#print axioms Kasumi.Impact.Fan.plateau_layer
#print axioms Kasumi.Impact.Fan.head_F
#print axioms Kasumi.Impact.Fan.tail_F
#print axioms Kasumi.Impact.Fan.work_negative
#print axioms Kasumi.Impact.Fan.entropy_balance
