import SimplexGain

/-! A sharp componentwise bound at any reference point for perturbations
of face increments and sampled equations. Attainment is local to the two
independent error boxes. Coupled face rates may attain a smaller value. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ} {α : Type} [Fintype α] {F u : Field I} {Z : Scalar I}
  {δ η β : Side I → ℝ} {c d ε : Index I n → ℝ} {p : Scalar I}

def boxRadius (b k : α → ℝ) := ∑ i, b i * |k i|

omit [Fintype I] [DecidableEq I] in
theorem box_estimate {r b : α → ℝ} (h : ∀ i, |r i| ≤ b i) (k : α → ℝ) :
    |∑ i, r i * k i| ≤ boxRadius b k := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [Fintype I] [DecidableEq I] in
theorem peak_box {b : α → ℝ} (h : ∀ i, 0 ≤ b i) (k : α → ℝ) :
    ∃ r : α → ℝ, (∀ i, |r i| = b i) ∧ ∑ i, r i * k i = boxRadius b k := by
  refine ⟨fun i => if 0 ≤ k i then b i else -b i,fun i => ?_,sum_congr rfl fun i _ => ?_⟩
  · dsimp only
    split <;> simp [abs_of_nonneg (h i)]
  · dsimp only
    split
    · next hi => rw [abs_of_nonneg hi]
    · next hi => rw [abs_of_neg (not_le.mp hi),mul_neg,neg_mul]

def velocityRadius (F : Field I) (Z : Scalar I) (β : Side I → ℝ)
    (ε : Index I n → ℝ) (j : I) (x : Pt I) :=
  boxRadius β (fun f => faceGain F Z f j x) + boxRadius ε (fun a => sampleGain F Z a j x)

theorem velocity_error (hn : n ≠ 0) (F u : Field I) (Z : Scalar I) (δ η : Side I → ℝ)
    (he : ∀ a, assembled d a = p (node a)) (c : Index I n → ℝ) (j : I) (x : Pt I) :
    transport F Z u η d j x - transport F Z u δ c j x =
      (∑ f, (η f-δ f)*faceGain F Z f j x) +
        ∑ a, sampleError p c a * sampleGain F Z a j x := by
  rw [transport_modes hn,transport_modes hn]
  simp only [sampleError,he,sub_mul,sum_sub_distrib]
  ring

theorem velocity_bound (hn : n ≠ 0) (F u : Field I) (Z : Scalar I)
    (he : ∀ a, assembled d a = p (node a))
    (hδ : ∀ f, |η f-δ f| ≤ β f) (hc : ∀ a, |sampleError p c a| ≤ ε a)
    (j : I) (x : Pt I) :
    |transport F Z u η d j x - transport F Z u δ c j x| ≤ velocityRadius F Z β ε j x := by
  rw [velocity_error hn F u Z δ η he c j x]
  exact (abs_add_le _ _).trans (add_le_add
    (box_estimate (r := fun f => η f-δ f) hδ _) (box_estimate hc _))

theorem velocity_attained (hn : n ≠ 0) (F u : Field I) (Z : Scalar I) (η : Side I → ℝ)
    (he : ∀ a, assembled d a = p (node a)) (hb : ∀ f, 0 ≤ β f) (hε : ∀ a, 0 ≤ ε a)
    (j : I) (x : Pt I) :
    ∃ (δ : Side I → ℝ) (c : Index I n → ℝ), (∀ f, |η f-δ f| = β f) ∧
      (∀ a, |sampleError p c a| = ε a) ∧
      transport F Z u η d j x - transport F Z u δ c j x = velocityRadius F Z β ε j x := by
  obtain ⟨r,hr,he₁⟩ := peak_box hb (fun f => faceGain F Z f j x)
  obtain ⟨s,hs,he₂⟩ := peak_box hε (fun a => sampleGain F Z a j x)
  obtain ⟨c,hc⟩ := sample_error_surj hn p s
  refine ⟨fun f => η f-r f,c,fun f => by rw [sub_sub_cancel,hr],by rw [hc]; exact hs,?_⟩
  rw [velocity_error hn F u Z _ _ he c _ _,hc,he₂]
  simp only [sub_sub_cancel,he₁,velocityRadius]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.box_estimate
#print axioms Kasumi.Simplex.peak_box
#print axioms Kasumi.Simplex.velocity_error
#print axioms Kasumi.Simplex.velocity_bound
#print axioms Kasumi.Simplex.velocity_attained
