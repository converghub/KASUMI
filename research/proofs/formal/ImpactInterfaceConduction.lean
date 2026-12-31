import ImpactInterfaceCore
import CoupledSlip

/-! Two conducting shear layers at unequal positive interface temperatures.
The traction law depends on both temperatures and cubically on the slip.
The same coefficient appears in the two bulk viscosities. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled PhaseAffine Finset

structure Junction where
  L : ℝ
  R : ℝ
  α : ℝ
  warmL : 0 < L
  warmR : 0 < R
  left : 0 ≤ α
  right : α ≤ 1

def planeNormal : Vec := ![0,1,0]

theorem plane_unit : dot planeNormal planeNormal = 1 := by
  norm_num [dot,planeNormal,Fin.sum_univ_three,Contact.last3]

def dragLaw (a b : ℝ) (w : Vec) : Vec := fun i => (a+b)/2 * (1 + dot w w) * w i

theorem drag_power (a b : ℝ) (w : Vec) :
    dot (dragLaw a b w) w = (a+b)/2 * (1 + dot w w) * dot w w := by
  unfold dragLaw
  simp only [dot,mul_assoc,←mul_sum]

variable (J : Junction)

def plateBoundary : Boundary where
  γ := 0
  κ := 0
  α := J.α
  k := J.L + J.R
  shear := dragLaw
  tension := le_rfl
  left := J.left
  right := J.right
  conduction := (add_pos J.warmL J.warmR).le
  dissipates := by
    intro a b ha hb w
    have hw : 0 ≤ dot w w := sum_nonneg fun _ _ => mul_self_nonneg _
    rw [drag_power]
    positivity

def leftLip :=
  Sliding.layer J.L (J.L+J.R) (J.L+J.R) (J.L-J.R-J.α)

def rightLip :=
  Sliding.layer J.R (J.L+J.R) (J.L+J.R) (J.L-J.R-J.α+1)

theorem lip_bulk (x : X) :
    Equations (leftLip J) x 0 0 ∧ Equations (rightLip J) x 0 0 ∧
    viscosity (leftLip J) x = J.L+J.R ∧ viscosity (rightLip J) x = J.L+J.R ∧
    (∀ i : Axis, (leftLip J).q x i = -dx i.succ (leftLip J).θ x) ∧
    (∀ i : Axis, (rightLip J).q x i = -dx i.succ (rightLip J).θ x) := by
  have hp := (add_pos J.warmL J.warmR).le
  exact ⟨Sliding.equations _ _ _ _ _ hp,Sliding.equations _ _ _ _ _ hp,
    Sliding.viscous_rate _ _ _ _ _,Sliding.viscous_rate _ _ _ _ _,
    Sliding.fourier _ _ _ _,Sliding.fourier _ _ _ _⟩

variable {x : X}

theorem lip_temperature (hx : x 2 = 0) :
    (leftLip J).θ x = J.L ∧ (rightLip J).θ x = J.R := by
  simp [leftLip,rightLip,Sliding.layer,Sliding.temperature,hx]

theorem lip_slip (x : X) : (rightLip J).v x - (leftLip J).v x = ![1,0,0] := by
  funext i
  fin_cases i <;> simp [rightLip,leftLip,Sliding.layer,Contact.last3]

theorem lip_power (hx : x 2 = 0) :
    sliding (plateBoundary J) (leftLip J) (rightLip J) x = J.L+J.R := by
  obtain ⟨hl,hr⟩ := lip_temperature J hx
  rw [sliding,friction,lip_slip J x,hl,hr]
  change dot (dragLaw J.L J.R _) _ = _
  rw [drag_power]
  norm_num [dot,Fin.sum_univ_three,Contact.last3]

theorem lip_force (T β c : ℝ) (x : X) :
    force (Sliding.layer T β β c) x planeNormal = ![β,-1,0] := by
  funext i
  rw [force,Sliding.stress_eq]
  fin_cases i <;> simp [dot,planeNormal,Sliding.sigma,Fin.sum_univ_three,Contact.last3]

theorem lip_slide (hx : x 2 = 0) :
    Slide (plateBoundary J) (leftLip J) (rightLip J) x planeNormal 0 := by
  obtain ⟨hl,hr⟩ := lip_temperature J hx
  refine ⟨zero_lt_one,zero_lt_one,hl.symm ▸ J.warmL,hr.symm ▸ J.warmR,?_,?_,
    fun i => ?_,fun i => ?_,?_,?_⟩
  · simp [leftLip,Sliding.layer,dot,planeNormal,Fin.sum_univ_three,Contact.last3]
  · simp [rightLip,Sliding.layer,dot,planeNormal,Fin.sum_univ_three,Contact.last3]
  · rw [friction,hl,hr,lip_slip]
    unfold leftLip
    rw [lip_force]
    fin_cases i <;> norm_num [dot,planeNormal,plateBoundary,dragLaw,
      Fin.sum_univ_three,Contact.last3]
  · unfold leftLip rightLip
    rw [lip_force,lip_force]
    simp [plateBoundary]
  · rw [transfer,hl,hr,lip_power J hx]
    simp [leftLip,Sliding.layer,dot,planeNormal,plateBoundary,hx,Fin.sum_univ_three,Contact.last3]
    ring
  rw [transfer,hl,hr,lip_power J hx]
  simp [rightLip,Sliding.layer,dot,planeNormal,plateBoundary,hx,Fin.sum_univ_three,Contact.last3]
  ring

theorem lip_law (hx : x 2 = 0) :
    Law (leftLip J) (rightLip J) x planeNormal 0 0 0 (J.L+J.R) 0 0 := by
  have h := Law.slide (lip_slide J hx)
  rw [lip_power J hx] at h
  have hf : capillary planeNormal (plateBoundary J).γ (plateBoundary J).κ = 0 := by
    funext i
    simp [capillary,plateBoundary]
  rw [hf] at h
  simpa only [surfacePower,plateBoundary,zero_mul,neg_zero] using h

theorem lip_entropy (hx : x 2 = 0) :
    0 < entropyFlux (rightLip J) x planeNormal - entropyFlux (leftLip J) x planeNormal := by
  obtain ⟨hl,hr⟩ := lip_temperature J hx
  rw [(slide_entropy (lip_slide J hx)).1,hl,hr,lip_power J hx]
  have hp := J.warmL
  have hq := J.warmR
  have ha := J.left
  have hb := sub_nonneg.mpr J.right
  change 0 < (J.L+J.R)*(J.L-J.R)^2 / (J.L*J.R) +
    (J.L+J.R)*(J.α / J.L + (1-J.α) / J.R)
  apply add_pos_of_nonneg_of_pos (by positivity)
  apply mul_pos (add_pos hp hq)
  rcases ha.eq_or_lt with he|he
  · rw [←he]
    positivity
  exact add_pos_of_pos_of_nonneg (div_pos he hp) (div_nonneg hb hq.le)

theorem lip_positive (hx : x 2 = 0) :
    ∀ᶠ y in nhds x, 0 < (leftLip J).θ y ∧ 0 < (rightLip J).θ y :=
  (Sliding.positive_near _ _ _ _ _ J.warmL hx).and
    (Sliding.positive_near _ _ _ _ _ J.warmR hx)

theorem lip_transport (hx : x 2 = 0) (h : J.R < J.L) :
    0 < transfer (plateBoundary J) (leftLip J) (rightLip J) x ∧
    0 < sliding (plateBoundary J) (leftLip J) (rightLip J) x := by
  obtain ⟨hl,hr⟩ := lip_temperature J hx
  rw [transfer,hl,hr,lip_power J hx]
  exact ⟨mul_pos (add_pos J.warmL J.warmR) (sub_pos.mpr h),add_pos J.warmL J.warmR⟩

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.plane_unit
#print axioms Kasumi.Impact.Interface.drag_power
#print axioms Kasumi.Impact.Interface.lip_bulk
#print axioms Kasumi.Impact.Interface.lip_temperature
#print axioms Kasumi.Impact.Interface.lip_slip
#print axioms Kasumi.Impact.Interface.lip_power
#print axioms Kasumi.Impact.Interface.lip_force
#print axioms Kasumi.Impact.Interface.lip_slide
#print axioms Kasumi.Impact.Interface.lip_law
#print axioms Kasumi.Impact.Interface.lip_entropy
#print axioms Kasumi.Impact.Interface.lip_positive
#print axioms Kasumi.Impact.Interface.lip_transport
