import ImpactRelaxTrial
import FVTube

/-! The shifted conservative chord remains on the same invariant line.
Its exact one-sided growth rate is −1 even in the terminal moving frame.
This allows a resolvent at every positive step size. -/
noncomputable section
namespace Kasumi.Impact.Relax
open CompareFV FaceHeat FVTube DefectTube Real

abbrev Key := Keys Unit Bool Unit

def direction (b : ℝ) (k : Key) : ℝ :=
  match k.2 with
  | none => 0
  | some none => -b
  | some (some _) => orient k.1.2

def width (b : ℝ) := √(2 + 2*b^2)

def plan (u : ℝ) : Plan Unit Bool Unit where
  domain q := ∃ x, q = state u x
  L _ := 1
  T _ := 0
  μ _ := -1
  mass := 1

theorem mixed (u x y θ : ℝ) :
    mix gas θ (state u x) (state u y) = state u ((1-θ)*x + θ*y) := by
  simp [mix,gas,state,show 1-θ+θ = 1 by ring]
  refine ⟨?_,?_,?_⟩
  · funext c i j
    ring
  · funext c i
    ring
  funext c i
  cases i <;> simp [orient] <;> ring

theorem span_length (b : ℝ) : len (direction b) = width b := by
  simp [len,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,direction,orient,width]
  congr 1
  ring

theorem width_pos (b : ℝ) : 0 < width b := by unfold width; positivity

theorem coordinates (u b x y : ℝ) :
    coords (state u b).u (state u y) - coords (state u b).u (state u x) =
      (y-x) • direction b := by
  funext k
  rcases k with ⟨⟨c,i⟩,_|(_|j)⟩
  · simp [coords,block,state,direction]
  · cases i <;> simp [coords,block,state,direction,orient] <;> ring
  simp [coords,block,state,direction]
  ring

theorem rates (u b x s : ℝ) :
    rhs scheme (state u b).u s (state u x) = (-x) • direction b := by
  funext k
  rcases k with ⟨⟨c,i⟩,_|(_|j)⟩
  · simp only [rhs,scheme,block,no_mass]
    simp [direction]
  · simp only [rhs,scheme,block,no_mass,no_energy,acceleration]
    cases i <;> simp [state,direction,orient] <;> ring
  simp only [rhs,scheme,block,no_mass,acceleration]
  simp [direction]
  ring

theorem defect_vector (u b s h x y : ℝ) :
    DefectTube.defect (coords (state u b).u) (rhs scheme (state u b).u) s h
      (state u x) (state u y) = residual h x y • direction b := by
  rw [DefectTube.defect,coordinates,rates,smul_smul,←sub_smul]
  congr 1
  unfold residual
  ring

theorem contracting (u b x y s : ℝ) :
    rhs scheme (state u b).u s (state u y) - rhs scheme (state u b).u s (state u x) =
      -(coords (state u b).u (state u y) - coords (state u b).u (state u x)) := by
  rw [rates,rates,coordinates,←sub_smul,←neg_smul]
  congr 1
  ring

theorem rate_bound (u b a e : ℝ) :
    modulus scheme (state u b).u (plan u).domain a e 1 0 := by
  rintro s _ r _ q p ⟨y,rfl⟩ ⟨x,rfl⟩
  have h : rhs scheme (state u b).u r (state u x) =
      rhs scheme (state u b).u s (state u x) := rfl
  rw [h,contracting,one_mul,zero_mul,add_zero]
  simp only [len,Pi.neg_apply,neg_sq,le_refl]

theorem stability (u b s : ℝ) :
    stable (coords (state u b).u) (rhs scheme (state u b).u) (plan u).domain s (-1) := by
  rintro q p ⟨y,rfl⟩ ⟨x,rfl⟩
  rw [contracting,square]
  simp only [pair,Pi.neg_apply,pow_two,mul_neg,Finset.sum_neg_distrib,neg_one_mul,le_refl]

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.mixed
#print axioms Kasumi.Impact.Relax.span_length
#print axioms Kasumi.Impact.Relax.width_pos
#print axioms Kasumi.Impact.Relax.coordinates
#print axioms Kasumi.Impact.Relax.rates
#print axioms Kasumi.Impact.Relax.defect_vector
#print axioms Kasumi.Impact.Relax.contracting
#print axioms Kasumi.Impact.Relax.rate_bound
#print axioms Kasumi.Impact.Relax.stability
