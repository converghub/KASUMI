import SimplexOrientation

/-! Tensor controls for every scalar polynomial of degree at most d,
with d the dimension. A monomial is a product of d affine factors after
padding with ones. Symmetrizing the coefficients leaves its value unchanged. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def blend (C : Word I → ℝ) (x : Pt I) := ∑ w, weight w x * C w

def SymmetricControls (C : Word I → ℝ) :=
  ∀ w v, v ∈ orbitWords w → C v = C w

theorem weight_degree (w : Word I) : Poly (Fintype.card I) (weight w) := by
  have h := poly_prod univ (k := fun _ : I => 1) (p := fun i => bary (w i))
    (fun i _ => poly_bary _)
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using h

theorem blend_degree (C : Word I → ℝ) : Poly (Fintype.card I) (blend C) := by
  have h := poly_sum univ (p := fun w x => C w * weight w x)
    (fun w _ => (weight_degree w).scale _)
  unfold blend
  simpa only [mul_comm (C _) _] using h

theorem factors_exist (a : Power I) (ha : total a ≤ Fintype.card I) :
    ∃ f : I → Scalar I, (∀ i, Poly 1 (f i)) ∧ ∀ x, ∏ i, f i x = mon a x := by
  let T := (Σ i, Fin (a i)) ⊕ Fin (Fintype.card I - total a)
  have ht : Fintype.card I = Fintype.card T := by
    simp only [T,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
    exact (Nat.add_sub_of_le ha).symm
  let e := Fintype.equivOfCardEq ht
  let g : T → Scalar I := Sum.elim (fun z => coord z.1) (fun _ _ => 1)
  have hg (t : T) : Poly 1 (g t) := by
    cases t with
    | inl z => exact poly_coord _
    | inr k => exact poly_const _ _
  refine ⟨fun i => g (e i),fun i => hg _,fun x => ?_⟩
  calc
    _ = ∏ j : T, g j x := Equiv.prod_comp e (fun j => g j x)
    _ = _ := by
      simp [T,Fintype.prod_sum_type,Fintype.prod_sigma,g,coord,mon]

theorem mon_controls (a : Power I) (ha : total a ≤ Fintype.card I) :
    ∃ C, blend C = mon a := by
  obtain ⟨f,hf,he⟩ := factors_exist a ha
  refine ⟨fun w => ∏ i, f i (knot (w i)),?_⟩
  funext x
  rw [← he x]
  symm
  calc
    _ = ∏ i, ∑ v, bary v x * f i (knot v) := prod_congr rfl fun i _ => affine_corner (hf i) x
    _ = _ := by
      rw [Fintype.prod_sum (fun i v => bary v x * f i (knot v))]
      simp only [prod_mul_distrib,blend,weight]

theorem control_expansion {p : Scalar I} (hp : Poly (Fintype.card I) p) : ∃ C, blend C = p := by
  induction hp with
  | term a ha => exact mon_controls _ ha
  | add _ _ h₁ h₂ =>
    obtain ⟨c,rfl⟩ := h₁
    obtain ⟨d,rfl⟩ := h₂
    refine ⟨fun w => c w + d w,?_⟩
    funext x; simp only [blend,mul_add,sum_add_distrib]
  | scale s _ ih =>
    obtain ⟨c,rfl⟩ := ih
    refine ⟨fun w => s*c w,?_⟩
    funext x; simp only [blend,mul_sum,mul_left_comm (weight _ _) s]

theorem symmetric_expansion {p : Scalar I} (hp : Poly (Fintype.card I) p) :
    ∃ C, SymmetricControls C ∧ blend C = p := by
  obtain ⟨c,rfl⟩ := control_expansion hp
  refine ⟨orbitMean c,?_,funext (orbit_average c)⟩
  intro w v h
  unfold orbitMean
  rw [orbit_same h]

theorem sampled_expansion [Nonempty I] {p : Scalar I} (hp : Poly (Fintype.card I) p)
    {C : Word I → ℝ} (h : ∀ a : Index I (Fintype.card I), blend C (node a) = p (node a)) :
    blend C = p := unisolvent Fintype.card_ne_zero (blend_degree C) hp h

end Kasumi.Simplex

#print axioms Kasumi.Simplex.weight_degree
#print axioms Kasumi.Simplex.blend_degree
#print axioms Kasumi.Simplex.factors_exist
#print axioms Kasumi.Simplex.mon_controls
#print axioms Kasumi.Simplex.control_expansion
#print axioms Kasumi.Simplex.symmetric_expansion
#print axioms Kasumi.Simplex.sampled_expansion
