import medium_acc_system

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

/-- Different allocations can give exactly the same motion, stress and
total loss even with noiseless observations at every time and label. -/
theorem indistinguishable {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    ∃ d e : Fin 4 → ℝ, Matched b p (modulus b p) d ∧ Matched b p (modulus b p) e ∧
      (∀ L ρl ρs t y, Bar.stress b L ρl ρs (modulus b p) d t y =
        Bar.stress b L ρl ρs (modulus b p) e t y) ∧
      (∀ M t, ∑ i, fiveHeat M b d t i = ∑ i, fiveHeat M b e t i) ∧
      ∀ M t, 0 < t → fiveHeat M b d t 1 < fiveHeat M b e t 1 := by
  let d := loss b p
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let e := d ∘ σ
  have he (w : ℝ) : ∑ i, e i*w = ∑ i, d i*w :=
    Equiv.sum_comp σ (fun i => d i*w)
  obtain ⟨hk,hd,hm⟩ := tune hb hp
  refine ⟨d,e,⟨hk,hd,hm⟩,⟨hk,fun i => hd (σ i),by rw [he]; exact hm⟩,?_,?_,?_⟩
  · intro L ρl ρs t y
    rw [Bar.stress,Bar.stress,he]
  · intro M t
    rw [five_total,five_total,he]
  · intro M t ht
    have h01 : d 0 < d 1 := by
      unfold d loss
      exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by norm_num; linarith)
    have h1 : e 0 = d 1 := by simp [e,σ]
    change d 0*(2*b)^5*t^5 < e 0*(2*b)^5*t^5
    rw [h1]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h01 (by positivity)) (by positivity)

/-- With the other terms fixed, three individual readings and the total
determine the fourth. The triangle bound keeps their errors separate. -/
theorem fourth_error {a b c d A B C T ea eb ec et : ℝ}
    (ha : |A-a| ≤ ea) (hb : |B-b| ≤ eb) (hc : |C-c| ≤ ec)
    (ht : |T-(a+b+c+d)| ≤ et) : |(T-A-B-C)-d| ≤ et+ea+eb+ec := by
  rw [abs_le] at *
  constructor <;> linarith

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.indistinguishable
#print axioms Kasumi.FreeBoundary.Medium.Driven.fourth_error
