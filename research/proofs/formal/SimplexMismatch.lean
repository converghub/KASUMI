import SimplexInterface

/-! A warning about validating adjacency. Two endpoint-matched P2 edges
with distinct midpoints can have opposite integrated outward rates but
fail even the first moment. The graph balance alone cannot detect this. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

def seam (a b : ℝ) : Field Plane :=
  ![coord 0,fun x => a * (x 0 * (1-x 0)) + b * x 1]
def across : Field Plane := ![fun _ => 1,fun _ => 0]
def bottom : Side Plane := some 1
def seamFlow (a b : ℝ) := applyMatrix (fun i j x => b * adj2 (seam a b) i j x) across

theorem seam_shape (a b : ℝ) : ∀ i, Poly 2 (seam a b i) := by
  intro i
  fin_cases i
  · exact poly_mono (poly_coord _) (by decide)
  · exact ((poly_mul (poly_coord 0) (poly_sub (poly_const 1 1) (poly_coord 0))).scale a).add
      (poly_mono ((poly_coord 1).scale b) (by decide))

theorem seam_jac (a b : ℝ) (x : Pt Plane) :
    jac (seam a b) 0 0 x = 1 ∧ jac (seam a b) 0 1 x = 0 ∧
    jac (seam a b) 1 0 x = a*(1-2*x 0) ∧ jac (seam a b) 1 1 x = b := by
  have h (i : Plane) := (((hasD_coord i 0 x).times
    ((hasD_const i 1 x).minus (hasD_coord i 0 x))).smul a).plus ((hasD_coord i 1 x).smul b)
  refine ⟨(hasD_coord 0 0 x).der,(hasD_coord 1 0 x).der,?_,?_⟩
  · convert (h 0).der using 1
    simp only [coord,if_true,if_pos rfl,if_neg (show (1 : Plane) ≠ 0 by decide)]; ring
  · convert (h 1).der using 1
    simp [coord]

theorem seam_det (a b : ℝ) (x : Pt Plane) : det2 (seam a b) x = b := by
  obtain ⟨h₁,h₂,_,h₄⟩ := seam_jac a b x
  rw [det2,minor,h₁,h₂,h₄,mul_zero,one_mul,sub_zero]

theorem seam_trace (a b : ℝ) :
    normal (seamFlow a b) bottom = fun x => b * (a*(1-2*x 0)) := by
  funext x
  obtain ⟨_,_,h,_⟩ := seam_jac a b x
  simp [seamFlow,normal,bottom,applyMatrix,Fin.sum_univ_two,adj2,across,h]

theorem bottom_monomial (R : Rule Plane 2) (k : ℕ) (hk : k ≤ 2) :
    R.Q bottom (fun x => x 0 ^ k) = 1/((k:ℝ)+1) := by
  have ht : total (![k,0] : Power Plane) = k := by simp [total,Fin.sum_univ_two]
  have he : mon (![k,0] : Power Plane) = fun x => x 0 ^ k := by
    funext x; simp [mon,Fin.prod_univ_two]
  rw [← he,R.moments _ _ (ht.le.trans hk)]
  simp [faceMoment,bottom,moment,ht,numerator,Fin.prod_univ_two,fact]
  rw [Nat.add_comm 1 k,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hn : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp
  ring

theorem seam_moments (R : Rule Plane 2) (a b : ℝ) :
    rate R (seamFlow a b) bottom = 0 ∧
      rate R (carry (seamFlow a b) (coord 0)) bottom = -b*a/6 := by
  have hm (k : ℕ) (hk : k ≤ 2) (hk' : k+1 ≤ 2) :
      R.Q bottom (fun x => b * (a*(1-2*x 0)) * x 0^k) =
        b*a*(1/((k:ℝ)+1)-2/(((k+1:ℕ):ℝ)+1)) := by
    have hf : (fun x : Pt Plane => b * (a*(1-2*x 0)) * x 0^k) =
        (b*a) • (fun x : Pt Plane => x 0 ^ k) - (2*b*a) • (fun x : Pt Plane => x 0 ^ (k+1)) := by
      funext y
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pow_succ]
      ring
    rw [hf,map_sub,map_smul,map_smul,bottom_monomial R k hk,bottom_monomial R (k+1) hk']
    simp only [smul_eq_mul]
    ring
  have hc : normal (carry (seamFlow a b) (coord 0)) bottom =
      fun x => normal (seamFlow a b) bottom x * x 0 := funext fun y => normal_carry _ _ _ y
  constructor
  · rw [rate,seam_trace]
    have h := hm 0 (by decide) (by decide)
    norm_num at h
    rw [h,zero_div]
  · rw [rate,hc,seam_trace]
    have h := hm 1 (by decide) (by decide)
    norm_num at h
    rw [h]
    norm_num [fact]
    ring

theorem mismatched_edges (R : Rule Plane 2) :
    (∀ x, det2 (seam 0 1) x = 1 ∧ det2 (seam (-1) (-1)) x = -1) ∧
    (∀ x, OnFace bottom x → (x 0 = 0 ∨ x 0 = 1) →
      point (seam 0 1) x = point (seam (-1) (-1)) x) ∧
    rate R (seamFlow 0 1) bottom + rate R (seamFlow (-1) (-1)) bottom = 0 ∧
    rate R (carry (seamFlow 0 1) (coord 0)) bottom +
      rate R (carry (seamFlow (-1) (-1)) (coord 0)) bottom = -1/6 := by
  refine ⟨fun x => ⟨seam_det _ _ _,seam_det _ _ _⟩,?_,?_,?_⟩
  · intro x hx h
    have h₁ : x 1 = 0 := hx
    funext i
    fin_cases i <;> rcases h with h|h <;> simp [point,seam,h,h₁]
  · rw [(seam_moments R _ _).1,(seam_moments R _ _).1,add_zero]
  · rw [(seam_moments R _ _).2,(seam_moments R _ _).2]; norm_num

end Kasumi.Simplex

#print axioms Kasumi.Simplex.seam_shape
#print axioms Kasumi.Simplex.seam_jac
#print axioms Kasumi.Simplex.seam_det
#print axioms Kasumi.Simplex.seam_trace
#print axioms Kasumi.Simplex.bottom_monomial
#print axioms Kasumi.Simplex.seam_moments
#print axioms Kasumi.Simplex.mismatched_edges
