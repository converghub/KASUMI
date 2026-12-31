import ImpactInterfaceFlux

/-! An impermeable interface with surface tension, tangential resistance
and interfacial heat transfer. The resistance may be nonlinear, anisotropic
and temperature dependent. A fraction α of its power returns to the left.
The two normal heat fluxes are prescribed independently by this model.
The total power balance and entropy production are consequences. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

def capillary (ν : Vec) (γ κ : ℝ) : Vec := fun i => -(γ * κ) * ν i
def surfacePower (D γ κ : ℝ) := -(γ * κ) * D

structure Boundary where
  γ : ℝ
  κ : ℝ
  α : ℝ
  k : ℝ
  shear : ℝ → ℝ → Vec → Vec
  tension : 0 ≤ γ
  left : 0 ≤ α
  right : α ≤ 1
  conduction : 0 ≤ k
  dissipates : ∀ a b, 0 < a → 0 < b → ∀ v, 0 ≤ dot (shear a b v) v

def friction (B : Boundary) (l r : Body) (x : X) :=
  B.shear (l.θ x) (r.θ x) (r.v x - l.v x)
def sliding (B : Boundary) (l r : Body) (x : X) :=
  dot (friction B l r x) (r.v x - l.v x)
def transfer (B : Boundary) (l r : Body) (x : X) := B.k * (l.θ x - r.θ x)

structure Slide (B : Boundary) (l r : Body) (x : X) (ν : Vec) (D : ℝ) : Prop where
  densityL : 0 < l.ρ x
  densityR : 0 < r.ρ x
  warmL : 0 < l.θ x
  warmR : 0 < r.θ x
  left : dot ν (l.v x) = D
  right : dot ν (r.v x) = D
  tangent : ∀ i, force l x ν i =
    dot (force l x ν) ν * ν i + friction B l r x i
  pressure : ∀ i, force r x ν i = force l x ν i + B.γ * B.κ * ν i
  heatL : dot ν (l.q x) = transfer B l r x - B.α * sliding B l r x
  heatR : dot ν (r.q x) = transfer B l r x + (1 - B.α) * sliding B l r x

variable {B : Boundary} {l r : Body} {x : X} {ν : Vec} {D : ℝ}

theorem slide_mass (h : Slide B l r x ν D) :
    rate l x ν D = 0 ∧ rate r x ν D = 0 := by
  simp [rate,h.left,h.right]

theorem slide_heat (h : Slide B l r x ν D) :
    dot ν (r.q x) - dot ν (l.q x) = sliding B l r x ∧ 0 ≤ sliding B l r x := by
  refine ⟨?_,B.dissipates _ _ h.warmL h.warmR _⟩
  rw [h.heatL,h.heatR]
  ring

theorem slide_work (h : Slide B l r x ν D) :
    dot (force r x ν) (r.v x) - dot (force l x ν) (l.v x) =
      sliding B l r x + B.γ * B.κ * D := by
  have hR : dot (force r x ν) (r.v x) =
      dot (force l x ν) (r.v x) + B.γ * B.κ * dot ν (r.v x) := by
    simp only [dot,h.pressure,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  have hL : dot (force l x ν) (r.v x) - dot (force l x ν) (l.v x) =
      dot (force l x ν) ν * (dot ν (r.v x) - dot ν (l.v x)) + sliding B l r x := by
    simp only [sliding,dot,Pi.sub_apply,←sum_sub_distrib,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have ht := h.tangent i
    unfold dot at ht
    linear_combination (r.v x i - l.v x i) * ht
  rw [h.left,h.right,sub_self,mul_zero,zero_add] at hL
  rw [hR,h.right]
  linarith only [hL]

theorem slide_total (h : Slide B l r x ν D) :
    normal (total r) x ν D - normal (total l) x ν D = surfacePower D B.γ B.κ := by
  obtain ⟨hl,hr⟩ := slide_mass h
  rw [normal_total,normal_total,hl,hr,zero_mul,zero_mul,surfacePower]
  linarith only [slide_work h,(slide_heat h).1]

def entropyFlux (b : Body) (x : X) (ν : Vec) := dot ν (b.q x) / b.θ x

theorem slide_entropy (h : Slide B l r x ν D) :
    entropyFlux r x ν - entropyFlux l x ν =
      B.k * (l.θ x - r.θ x)^2 / (l.θ x * r.θ x) +
        sliding B l r x * (B.α / l.θ x + (1 - B.α) / r.θ x) ∧
    0 ≤ entropyFlux r x ν - entropyFlux l x ν := by
  have hp := h.warmL
  have hq := h.warmR
  have eq : entropyFlux r x ν - entropyFlux l x ν =
      B.k * (l.θ x - r.θ x)^2 / (l.θ x * r.θ x) +
        sliding B l r x * (B.α / l.θ x + (1 - B.α) / r.θ x) := by
    rw [entropyFlux,entropyFlux,h.heatR,h.heatL,transfer]
    field_simp
    ring
  refine ⟨eq,?_⟩
  rw [eq]
  exact add_nonneg (div_nonneg (mul_nonneg B.conduction (sq_nonneg _)) (mul_pos hp hq).le)
    (mul_nonneg (slide_heat h).2 (add_nonneg (div_nonneg B.left hp.le)
      (div_nonneg (sub_nonneg.mpr B.right) hq.le)))

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.slide_mass
#print axioms Kasumi.Impact.Interface.slide_heat
#print axioms Kasumi.Impact.Interface.slide_work
#print axioms Kasumi.Impact.Interface.slide_total
#print axioms Kasumi.Impact.Interface.slide_entropy
