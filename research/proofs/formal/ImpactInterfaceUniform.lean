import ImpactInterfaceCore

/-! Constant fields used to realize discontinuities with exact equations
on each open side. Neither a residual force nor a bulk heat source is needed. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

def homogeneous (ρ e θ p : ℝ) (v : Vec) (F : Mat) (W : Mat → ℝ) (P : Mat → Mat)
    (isSolid : Bool) : Body where
  ρ := fun _ => ρ
  e := fun _ => e
  p := fun _ => p
  θ := fun _ => θ
  v := fun _ => v
  F := fun _ => F
  q := fun _ => 0
  W := W
  P := P
  μ := fun _ => 0
  ζ := fun _ => 0
  solid := isSolid

variable {ρ e θ p : ℝ} {v : Vec} {F : Mat} {W : Mat → ℝ} {P : Mat → Mat} {isSolid : Bool}

theorem homogeneous_stress (x : X) (i j : Axis) :
    stress (homogeneous ρ e θ p v F W P isSolid) x i j =
      (if i = j then -p else 0) + ρ * elastic (P F) F i j := by
  simp only [stress,homogeneous,zero_mul,mul_zero,add_zero]

theorem homogeneous_smooth (k : Slot) :
    let B := homogeneous ρ e θ p v F W P isSolid
    ContDiff ℝ 1 (mass B k) ∧ (∀ i, ContDiff ℝ 1 (momentum B i k)) ∧
    ContDiff ℝ 1 (total B k) ∧ ContDiff ℝ 1 (thermal B k) := by
  dsimp only
  unfold total momentum thermal traction mass stress
  simp only [kinetic,homogeneous,zero_mul,mul_zero,add_zero]
  exact ⟨contDiff_const,fun _ => contDiff_const,contDiff_const,contDiff_const⟩

theorem homogeneous_equations (hρ : 0 < ρ) (hW : Potential W P) (x : X) :
    Equations (homogeneous ρ e θ p v F W P isSolid) x 0 0 := by
  let B := homogeneous ρ e θ p v F W P isSolid
  have hs (k : Slot) := homogeneous_smooth (ρ:=ρ) (e:=e) (θ:=θ) (p:=p) (v:=v)
    (F:=F) (W:=W) (P:=P) (isSolid:=isSolid) k
  have h : Regular B x := ⟨hW,fun _ => differentiableAt_const _,
    fun _ _ => differentiableAt_const _,fun k => (hs k).1.differentiable le_rfl x,
    fun i k => ((hs k).2.1 i).differentiable le_rfl x,
    fun k => (hs k).2.2.2.differentiable le_rfl x,
    fun k => (hs k).2.2.1.differentiable le_rfl x⟩
  refine ⟨h,hρ,le_rfl,le_rfl,?_,fun i => ?_,?_,fun i j => ?_⟩
  · unfold divergence mass
    simp [dx,homogeneous]
  · unfold divergence momentum traction mass stress
    simp [dx,homogeneous]
  · unfold divergence total thermal momentum traction mass stress
    simp [dx,kinetic,homogeneous]
  simp [advect,grad,dF,stretch,dx,homogeneous]

def resting (ρ θ p : ℝ) (v : Vec) :=
  homogeneous ρ θ θ p v eye (fun _ => 0) (fun _ _ _ => 0) false

theorem resting_equations (hρ : 0 < ρ) (x : X) : Equations (resting ρ θ p v) x 0 0 :=
  homogeneous_equations hρ potential_zero x

theorem resting_force (x : X) (ν : Vec) (i : Axis) :
    force (resting ρ θ p v) x ν i = -p * ν i := by
  simp [force,resting,dot,homogeneous_stress,elastic,ite_mul]

def membrane (ρL ρR θ p γ κ : ℝ) (ν v : Vec) (x : X) : Contact.Face where
  n := ν
  w := v
  L := Seam.state (resting ρL θ (p + γ * κ) v) x
  R := Seam.state (resting ρR θ p v) x
  γ := γ
  κ := κ
  β := 0
  tangentialDiv := -κ * dot ν v

variable {ρL ρR γ κ : ℝ} {ν : Vec}

theorem membrane_law (hL : 0 < ρL) (hR : 0 < ρR) (hγ : 0 ≤ γ)
    (hn : dot ν ν = 1) (x : X) : Contact.Law (membrane ρL ρR θ p γ κ ν v x) := by
  let A := membrane ρL ρR θ p γ κ ν v x
  have tL (i : Axis) : Contact.traction A.n A.L i = -(p + γ * κ) * ν i := resting_force x ν i
  have tR (i : Axis) : Contact.traction A.n A.R i = -p * ν i := resting_force x ν i
  have hL' : Contact.mass A.n A.w A.L = 0 := by
    change ρL * (dot ν v - dot ν v) = 0
    ring
  have hR' : Contact.mass A.n A.w A.R = 0 := by
    change ρR * (dot ν v - dot ν v) = 0
    ring
  have workL (w : Vec) : dot (Contact.traction A.n A.L) w = -(p + γ * κ) * dot ν w := by
    simp only [dot,tL,mul_sum,mul_assoc]
  have workR : dot (Contact.traction A.n A.R) v = -p * dot ν v := by
    simp only [dot,tR,mul_sum,mul_assoc]
  change Contact.Law A
  refine ⟨hn,hL,hR,hγ,le_rfl,rfl,rfl,fun i => ?_,fun i => ?_,?_⟩
  · rw [Contact.momentum,Contact.momentum,hL',hR',tR,tL]
    change 0 * v i - -p * ν i - (0 * v i - -(p + γ * κ) * ν i) + γ * κ * ν i = 0
    ring
  · rw [tL,workL]
    change -(p + γ * κ) * ν i - -(p + γ * κ) * dot ν ν * ν i = 0 * (v i - v i)
    rw [hn]
    ring
  rw [Contact.energy,Contact.energy,hL',hR',zero_mul,zero_mul]
  change 0 + dot ν (0 : Vec) - dot (Contact.traction A.n A.R) v -
    (0 + dot ν (0 : Vec) - dot (Contact.traction A.n A.L) v) +
    γ * (-κ * dot ν v + κ * dot ν v) = γ * (-κ * dot ν v)
  rw [workR,workL]
  ring

theorem membrane_jump (hL : 0 < ρL) (hR : 0 < ρR) (hγ : 0 ≤ γ)
    (hn : dot ν ν = 1) (x : X) :
    let l := resting ρL θ (p + γ * κ) v
    let r := resting ρR θ p v
    Seam.Joint l r x ν (dot ν v) 0 0 0 ∧
    Law l r x ν (dot ν v) 0 0 0 (capillary ν γ κ) (surfacePower (dot ν v) γ κ) := by
  have h := membrane_law (θ:=θ) (p:=p) (v:=v) (κ:=κ) hL hR hγ hn x
  have z : Contact.slip (membrane ρL ρR θ p γ κ ν v x) = 0 := zero_mul _
  have a := Seam.Joint.surface rfl rfl rfl rfl h
  have b := Law.surface rfl rfl rfl rfl h
  rw [z] at a b
  exact ⟨a,b⟩

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.homogeneous_stress
#print axioms Kasumi.Impact.Interface.homogeneous_smooth
#print axioms Kasumi.Impact.Interface.homogeneous_equations
#print axioms Kasumi.Impact.Interface.resting_equations
#print axioms Kasumi.Impact.Interface.resting_force
#print axioms Kasumi.Impact.Interface.membrane_law
#print axioms Kasumi.Impact.Interface.membrane_jump
