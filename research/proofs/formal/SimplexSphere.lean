import SimplexProjection

/-! A computable pressure-correction error identity. For any balanced
candidate S and any pressure iterate with induced rates Q, the orthogonal
projection P lies on the inverse-weight sphere of diameter [S,Q]. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {π : Pairs C I}
  {W r t : Occurrence C I → ℝ} {p q : C → ℝ}

omit [DecidableEq I] [Fintype C] [DecidableEq C] in
theorem net_add (r t : Occurrence C I → ℝ) : net (r+t) = net r + net t :=
  funext fun i => incidence_add (localRates r i) (localRates t i)

omit [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C] in
theorem signed_add (hr : Signed π r) (ht : Signed π t) : Signed π (r+t) := by
  intro z hz
  simp only [Pi.add_apply]
  linarith [hr z hz,ht z hz]

omit [Fintype I] [Fintype C] in
theorem projected_twice (π : Pairs C I) (W r : Occurrence C I → ℝ) (p q : C → ℝ) :
    projected π W (projected π W r q) (p-q) = projected π W r p := by
  have h := correction_add π W (p-q) q
  rw [sub_add_cancel] at h
  rw [projected,projected,projected,h]
  funext z
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

omit [Fintype C] in
theorem feasible_shift (ht : Feasible π W r t) (q : C → ℝ) :
    Feasible π W (projected π W r q) t :=
  ⟨ht.1,ht.2.1,fun z h => (ht.2.2 z h).trans (projected_fixed π q r h).symm⟩

omit [Fintype C] [DecidableEq C] [DecidableEq I] in
theorem feasible_reflection {s : Occurrence C I → ℝ}
    (ht : Feasible π W r t) (hs : Feasible π W r s) : Feasible π W r (t+t-s) := by
  refine ⟨signed_sub (signed_add ht.1 ht.1) hs.1,?_,fun z h => ?_⟩
  · rw [net_sub,net_add,ht.2.1,hs.2.1,add_zero,sub_self]
  · simp [ht.2.2 z h,hs.2.2 z h]

theorem effort_reflection (π : Pairs C I) (W t s : Occurrence C I → ℝ) :
    effort π W (t+t-s-t) = effort π W (s-t) := by
  have h : t+t-s-t = -(s-t) := by
    funext z
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
    ring
  simp only [h,effort,Pi.neg_apply,neg_sq]

theorem sphere (g : Grounded π W) (hr : Signed π r)
    (hp : net (projected π W r p) = 0) (ht : Feasible π W r t) (q : C → ℝ) :
    let P := projected π W r p
    let Q := projected π W r q
    effort π W (P+P-t-Q) = effort π W (t-Q) := by
  have hQ := projected_signed g hr q
  have hP : net (projected π W (projected π W r q) (p-q)) = 0 := by
    rw [projected_twice,hp]
  have h₁ := pythagoras g hQ hP (feasible_shift ht q)
  have h₂ := pythagoras g hQ hP (feasible_shift
    (feasible_reflection (projected_feasible g hr hp) ht) q)
  rw [projected_twice] at h₁ h₂
  rw [effort_reflection] at h₂
  exact h₂.trans h₁.symm

theorem squared_face (g : Grounded π W) (hr : Signed π r) (z : Occurrence C I) :
    r z ^ 2 / W z ≤ effort π W r := by
  let d (y : Occurrence C I) := edgeWeight π y * r y ^ 2 / W y
  have hnn (y : Occurrence C I) (_ : y ∈ univ) : 0 ≤ d y :=
    div_nonneg (mul_nonneg (edgeWeight_pos π y).le (sq_nonneg _)) (g.nonnegative y)
  rw [effort,le_div_iff₀ (by norm_num)]
  by_cases h : π z = z
  · exact le_trans (show r z ^ 2 / W z * 2 = d z by
      simp only [d,edgeWeight,if_pos h]
      ring).le (single_le_sum hnn (mem_univ _))
  have h' : π (π z) ≠ π z := by rw [g.pair]; exact Ne.symm h
  have he : r z ^ 2 / W z * 2 = ∑ y ∈ ({z,π z} : Finset _), d y := by
    rw [sum_pair (Ne.symm h)]
    simp only [d,edgeWeight,if_neg h,if_neg h',g.symmetric,eq_neg_of_add_eq_zero_right (hr z h),
      neg_sq]
    ring
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i hi _ => hnn i hi)

theorem sphere_coordinate (g : Grounded π W) (hr : Signed π r)
    (hp : net (projected π W r p) = 0) (ht : Feasible π W r t) (q : C → ℝ)
    (z : Occurrence C I) :
    let P := projected π W r p
    let Q := projected π W r q
    (2 * P z - t z - Q z)^2 ≤ W z * effort π W (t-Q) := by
  let P := projected π W r p
  let Q := projected π W r q
  have h := signed_sub (signed_sub (signed_add (projected_signed g hr p)
    (projected_signed g hr p)) ht.1) (projected_signed g hr q)
  have hd := squared_face g h z
  have he : effort π W (P+P-t-Q) = effort π W (t-Q) := sphere g hr hp ht q
  rw [he] at hd
  dsimp only
  rcases (g.nonnegative z).eq_or_lt with hw | hw
  · rw [projected_fixed _ _ _ hw.symm,projected_fixed _ _ _ hw.symm,ht.2.2 z hw.symm,← hw]
    ring_nf
    exact le_rfl
  · rw [mul_comm (W z),two_mul]
    exact (div_le_iff₀ hw).mp hd

theorem sphere_radius (g : Grounded π W) (hr : Signed π r)
    (hp : net (projected π W r p) = 0) (ht : Feasible π W r t) (q : C → ℝ)
    (z : Occurrence C I) {b : ℝ} (h₀ : 0 ≤ b)
    (hb : W z * effort π W (t-projected π W r q) ≤ b^2) (w : ℝ) :
    |w - projected π W r p z| ≤ (|2*w - t z - projected π W r q z| + b) / 2 := by
  have he := sphere_coordinate g hr hp ht q z
  let P := projected π W r p z
  let Q := projected π W r q z
  have hs : |2*P - t z - Q| ≤ b := (sq_le_sq.mp (le_trans he hb)).trans_eq (abs_of_nonneg h₀)
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  change |w-P| * 2 ≤ |2*w - t z - Q| + b
  rw [mul_comm,show 2*|w-P| = |2*(w-P)| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)],
    show 2*(w-P) = (2*w-t z-Q)-(2*P-t z-Q) by ring]
  exact (abs_sub _ _).trans (add_le_add_left hs _)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.net_add
#print axioms Kasumi.Simplex.signed_add
#print axioms Kasumi.Simplex.projected_twice
#print axioms Kasumi.Simplex.feasible_shift
#print axioms Kasumi.Simplex.feasible_reflection
#print axioms Kasumi.Simplex.effort_reflection
#print axioms Kasumi.Simplex.sphere
#print axioms Kasumi.Simplex.squared_face
#print axioms Kasumi.Simplex.sphere_coordinate
#print axioms Kasumi.Simplex.sphere_radius
