import ConeBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Lifting signed reports on four rows into feasible flows. Each two-row
block has an outer row, an inner row and an exit to the other block. -/
noncomputable section
namespace Kasumi.Grid.Four

abbrev Site := HalfSite 2
abbrev A := slab 4 4 2
abbrev G := unitGrid 4 4

/-- Horizontal flows, vertical flows, and a prescribed transfer to the other block. -/
private def block (a b c d t : ℝ) : Prop :=
  ∃ u v w x y z : ℝ,
    |u| ≤ 1 ∧ |v| ≤ 1 ∧ |w| ≤ 1 ∧ |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧
    u + y = a ∧ v - u + z = b ∧ w + t - y = c ∧ x - w + t - z = d

private theorem separate {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) (hs : |a + b + c + d| ≤ 2) :
    block a b c d 0 := by
  refine ⟨(a+c)/2, (a+b+c+d)/2, (a+c)/2, (a+b+c+d)/2, (a-c)/2, (b-d)/2, ?_⟩
  simp only [abs_le] at ha hb hc hd hs ⊢
  constructor <;> repeat' first | constructor | linarith only [ha,hb,hc,hd,hs]

private theorem send : block 1 1 1 1 1 := by
  refine ⟨1/2, 1, 1/2, 1, 1/2, 1/2, ?_⟩
  norm_num [abs_le]

private theorem receive {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) (hs : a + b + c + d = -2) :
    block a b c d (-1) := by
  refine ⟨(a-b)/2, 0, (c-d)/2, 0, (a+b)/2, (a+b)/2, ?_⟩
  simp only [abs_le] at ha hb hc hd ⊢
  constructor <;> repeat' first | constructor | linarith only [ha,hb,hc,hd,hs]

private def rowH (a b : ℝ) := ![a,b,a,(0 : ℝ)]
private def rowV (c d : ℝ) := ![c,d,-d,-c]

private theorem rowH_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (j : Fin 4) :
    |rowH a b j| ≤ 1 := by
  fin_cases j <;> simp [rowH,ha,hb]

private theorem rowV_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (j : Fin 4) :
    |rowV a b j| ≤ 1 := by
  fin_cases j <;> simp [rowV,ha,hb]

private theorem scat (f : Fin 4 → ℝ) (j : Fin 4) :
    ∑ i : Fin 4, ((if i = j then f i else 0) - (if next i = j then f i else 0)) =
    ![f 0,f 1 - f 0,f 2 - f 1,-f 2] j := by
  have n₀ : next (0 : Fin 4) = 1 := rfl
  have n₁ : next (1 : Fin 4) = 2 := rfl
  have n₂ : next (2 : Fin 4) = 3 := rfl
  have n₃ : next (3 : Fin 4) = 3 := rfl
  fin_cases j <;> simp (config := {decide := true}) [Fin.sum_univ_four, n₀, n₁, n₂, n₃]

private theorem cell_div (h v : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    div G (Sum.elim (Function.uncurry h) (Function.uncurry v)) (i,j) =
      ![h i 0,h i 1 - h i 0,h i 2 - h i 1,-h i 2] j +
      ![v 0 j,v 1 j - v 0 j,v 2 j - v 1 j,-v 2 j] i := by
  rw [div,Fintype.sum_sum_type,Fintype.sum_prod_type_right,Fintype.sum_prod_type]
  simp only [G,unitGrid,mesh,Sum.elim_inl,Sum.elim_inr,id_eq,Prod.mk.injEq,
    Function.uncurry]
  congr 1
  · conv_rhs => rw [← scat (h i) j]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [ite_and,Finset.sum_sub_distrib,Fintype.sum_ite_eq']
  · conv_rhs => rw [← scat (fun t => v t j) i]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hc (a b : Fin 4) : (a = i ∧ b = j) ↔ (b = j ∧ a = i) := and_comm
    simp only [hc,ite_and,Finset.sum_sub_distrib,Fintype.sum_ite_eq']

private theorem combine {r : Site → ℝ} (hr : ∀ i, |r i| ≤ 1) {t : ℝ} (ht : |t| ≤ 1)
    (h₀ : block (r (0,0)) (r (0,1)) (r (1,0)) (r (1,1)) t)
    (h₁ : block (r (3,0)) (r (3,1)) (r (2,0)) (r (2,1)) (-t)) :
    Input G (mirror r) := by
  obtain ⟨a,b,c,d,e,f,ha,hb,hc,hd,he,hf,s₀,s₁,s₂,s₃⟩ := h₀
  obtain ⟨u,v,w,x,y,z,hu,hv,hw,hx,hy,hz,s₄,s₅,s₆,s₇⟩ := h₁
  let H := ![rowH a b,rowH c d,rowH w x,rowH u v]
  let V := ![rowV e f,rowV t t,rowV (-y) (-z),rowV 0 0]
  refine ⟨⟨Sum.elim (Function.uncurry H) (Function.uncurry V), ?_, ?_⟩, ?_⟩
  · rintro (⟨i,j⟩|⟨i,j⟩)
    · change |H i j| ≤ 1
      fin_cases i
      · exact rowH_le ha hb _
      · exact rowH_le hc hd _
      · exact rowH_le hw hx _
      · exact rowH_le hu hv _
    · change |V i j| ≤ 1
      fin_cases i
      · exact rowV_le he hf _
      · exact rowV_le ht ht _
      · exact rowV_le (by simpa using hy) (by simpa using hz) _
      · exact rowV_le (by norm_num) (by norm_num) _
  · funext ⟨i,j⟩
    have hv₂ (c : Fin 4) : V 2 c = rowV (-y) (-z) c := rfl
    rw [cell_div,hv₂]
    fin_cases i <;> fin_cases j <;>
      norm_num [H,V,rowH,rowV,mirror,halfMap] <;>
       linarith! only [s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇]
  · intro i
    simp only [mirror]
    split <;> simpa using hr (halfMap i)

private theorem full {a b c d : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) (hs : 2 < a + b + c + d) :
    block a b c d 1 ∧ a + b + c + d = 4 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> norm_num at hs ⊢
  exact send

theorem split_total (r : Site → ℝ) : (∑ i, r i) =
    (r (0,0) + r (0,1) + r (1,0) + r (1,1)) +
    (r (3,0) + r (3,1) + r (2,0) + r (2,1)) := by
  change (∑ i : Fin 4 × Fin 2, r i) = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

/-- Every assignment of five pluses and three minuses admits a lift.
When four pluses form an end block, it exports two units vertically. -/
theorem lift_two {r : Site → ℝ} (hr : ∀ i, r i = 1 ∨ r i = -1) (h : (∑ i, r i) = 2) :
    Input G (mirror r) := by
  have hb (i : Site) : |r i| ≤ 1 := by rcases hr i with hi|hi <;> simp [hi]
  rw [split_total] at h
  by_cases ht : 2 < r (0,0) + r (0,1) + r (1,0) + r (1,1)
  · obtain ⟨hs,ha⟩ := full (hr _) (hr _) (hr _) (hr _) ht
    exact combine hb (by norm_num : |(1:ℝ)| ≤ 1) hs
      (receive (hb _) (hb _) (hb _) (hb _) (by linarith only [h,ha]))
  by_cases hu : 2 < r (3,0) + r (3,1) + r (2,0) + r (2,1)
  · obtain ⟨hs,ha⟩ := full (hr _) (hr _) (hr _) (hr _) hu
    refine combine hb (by norm_num : |(-1:ℝ)| ≤ 1)
      (receive (hb _) (hb _) (hb _) (hb _) (by linarith only [h,ha])) ?_
    simpa using hs
  refine combine hb (by norm_num : |(0:ℝ)| ≤ 1)
    (separate (hb _) (hb _) (hb _) (hb _) ?_) ?_
  · rw [abs_le]
    constructor <;> linarith only [ht,hu,h]
  · rw [neg_zero]
    apply separate (hb _) (hb _) (hb _) (hb _)
    rw [abs_le]
    constructor <;> linarith only [ht,hu,h]

theorem lift_four {r : Site → ℝ} (hr : ∀ i, r i = 1 ∨ r i = -1)
    (ht : r (0,0) + r (0,1) + r (1,0) + r (1,1) = 2)
    (hu : r (3,0) + r (3,1) + r (2,0) + r (2,1) = 2) : Input G (mirror r) := by
  have hb (i : Site) : |r i| ≤ 1 := by rcases hr i with hi|hi <;> simp [hi]
  refine combine hb (by norm_num : |(0:ℝ)| ≤ 1)
    (separate (hb _) (hb _) (hb _) (hb _) (by rw [ht]; norm_num)) ?_
  rw [neg_zero]
  exact separate (hb _) (hb _) (hb _) (hb _) (by rw [hu]; norm_num)

end Kasumi.Grid.Four
#print axioms Kasumi.Grid.Four.lift_two
#print axioms Kasumi.Grid.Four.lift_four
