import SimplexOrientation

/-! No fixed finite set of reference probes suffices to certify the sign
of every quadratic triangular map. A fold can be placed between probes.
The result concerns pointwise sign checks alone. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

def shiftX (a : ℝ) (x : Pt Plane) := x 0 - a
def bend (a h k : ℝ) : Field Plane :=
  ![fun x => (1/2 : ℝ)*(shiftX a x * shiftX a x) - h*x 1,
    fun x => shiftX a x * x 1 + k*x 0]

theorem shiftX_degree (a : ℝ) : Poly 1 (shiftX a) :=
  poly_sub (poly_coord _) (poly_const _ _)

theorem bend_degree (a h k : ℝ) (i : Plane) : Poly 2 (bend a h k i) := by
  have h₀ := shiftX_degree a
  fin_cases i
  · exact poly_sub ((poly_mul h₀ h₀).scale _) (poly_mono ((poly_coord _).scale _) (by decide))
  · exact (poly_mul h₀ (poly_coord _)).add (poly_mono ((poly_coord _).scale _) (by decide))

theorem bend_jac (a h k : ℝ) (x : Pt Plane) :
    jac (bend a h k) 0 0 x = x 0-a ∧ jac (bend a h k) 0 1 x = -h ∧
    jac (bend a h k) 1 0 x = x 1+k ∧ jac (bend a h k) 1 1 x = x 0-a := by
  have h₀ (j : Plane) : HasD j (shiftX a) (if (0 : Plane) = j then 1 else 0) x := by
    simpa only [sub_zero] using (hasD_coord j 0 x).minus (hasD_const j a x)
  have h₁ (j : Plane) := ((((h₀ j).times (h₀ j)).smul (1/2)).minus
    ((hasD_coord j 1 x).smul h)).der
  have h₂ (j : Plane) := (((h₀ j).times (hasD_coord j 1 x)).plus
    ((hasD_coord j 0 x).smul k)).der
  have e₁ := h₁ 0
  have e₂ := h₁ 1
  have e₃ := h₂ 0
  have e₄ := h₂ 1
  simp [jac,bend,coord,shiftX] at e₁ e₂ e₃ e₄ ⊢
  exact ⟨by rw [e₁]; ring,e₂,e₃,e₄⟩

theorem bend_det (a h k : ℝ) (x : Pt Plane) :
    det2 (bend a h k) x = (x 0-a)^2 + h*(x 1+k) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bend_jac a h k x
  rw [det2,minor,h₁,h₂,h₃,h₄]
  ring

theorem probe_window (P : Finset (Pt Plane)) :
    ∃ a h : ℝ, 0 < a ∧ a < 1/2 ∧ 0 < h ∧ h < a ∧ ∀ x ∈ P, h < |x 0-a| := by
  classical
  let S := insert (0 : ℝ) (P.image (fun x => x 0))
  obtain ⟨a,ha,hs⟩ := (Set.Ioo_infinite (show (0 : ℝ) < 1/2 by norm_num)).exists_not_mem_finset S
  obtain ⟨t,ht,hm⟩ := S.exists_min_image (fun r => |r-a|) (insert_nonempty _ _)
  have hn : t ≠ a := fun he => hs (he ▸ ht)
  have hp : 0 < |t-a| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hl := hm 0 (mem_insert_self _ _)
  simp only [zero_sub,abs_neg,abs_of_pos ha.1] at hl
  refine ⟨a,|t-a|/2,ha.1,ha.2,by linarith,by linarith,?_⟩
  intro x hx
  exact (show |t-a|/2 < |t-a| by linarith).trans_le (hm _ (mem_insert_of_mem (mem_image_of_mem _ hx)))

theorem hidden_fold (P : Finset (Pt Plane)) (hp : ∀ x ∈ P, Inside x) :
    ∃ F : Field Plane, (∀ i, Poly 2 (F i)) ∧ (∀ x ∈ P, 0 < det2 F x) ∧
      ∃ z, (∀ i, 0 < z i) ∧ 0 < slack z ∧ det2 F z < 0 := by
  obtain ⟨a,h,ha,hm,hh,hl,hp'⟩ := probe_window P
  refine ⟨bend a h (-h),bend_degree _ _ _,?_,![a,h/2],?_,?_,?_⟩
  · intro x hx
    rw [bend_det]
    have h₁ := hp' x hx
    have h₂ := mul_nonneg hh.le ((hp x hx).1 1)
    have h₃ := mul_pos (sub_pos.mpr h₁) (add_pos (abs_pos.mpr (sub_ne_zero.mpr
      (show x 0 ≠ a by intro he; simp [he] at h₁; linarith))) hh)
    nlinarith [sq_abs (x 0-a)]
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [slack,Fin.sum_univ_two]; linarith
  · rw [bend_det]
    simp
    nlinarith

end Kasumi.Simplex

#print axioms Kasumi.Simplex.shiftX_degree
#print axioms Kasumi.Simplex.bend_degree
#print axioms Kasumi.Simplex.bend_jac
#print axioms Kasumi.Simplex.bend_det
#print axioms Kasumi.Simplex.probe_window
#print axioms Kasumi.Simplex.hidden_fold
