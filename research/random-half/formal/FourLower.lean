import FourLowerPrior

/-! Sharp lower risk for two adaptive queries on the 4 by 4 square.
The two continuations need not read the same site. The second query
is allowed to repeat the first, including after folding by reflection. -/
noncomputable section
namespace Kasumi.Grid
open OrderLaw.Oracle (Reads)
namespace Four

/-- Pair the inputs of opposite sign. For each pattern exactly one member
of the pair reports +1 at the first folded site. This is its loss. -/
private def branch (F u v x y : ℝ) :=
  if x = 1 then |F - (if y = 1 then u else v)|
  else |-F - (if y = 1 then v else u)|

private def chord (F u v x y : ℝ) :=
  F - (x+y) * u / 2 - (x-y) * v / 2

private theorem peak_line (x y u v : ℝ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    chord 4 u v x y ≤ branch 4 u v x y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    norm_num [branch,chord] <;> linarith only [le_abs_self (4-u),le_abs_self (4-v),
      neg_le_abs (-4-u),neg_le_abs (-4-v)]

private theorem triple_line (x y u v : ℝ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    chord 2 u v x y + (if x = 1 ∧ y = 1 then |2-u| + u - 2 else 0)
      ≤ branch 2 u v x y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    norm_num [branch,chord] <;> linarith only [le_abs_self (2-u),le_abs_self (2-v),
      neg_le_abs (-2-u),neg_le_abs (-2-v)]

private theorem chord_sum {ι : Type} (S : Finset ι) (x y : ι → ℝ) (F u v M : ℝ)
    (hx : (∑ i ∈ S, x i) = M) (hy : (∑ i ∈ S, y i) = M) :
    (∑ i ∈ S, chord F u v (x i) (y i)) = S.card * F - M * u := by
  simp only [chord,div_eq_mul_inv,Finset.sum_sub_distrib,← Finset.sum_mul,
    Finset.sum_add_distrib,hx,hy,Finset.sum_const,nsmul_eq_mul]
  ring

private theorem peaks_branch (i j : Site) (u v : ℝ) :
    16 - 2*u ≤ ∑ t, branch 4 u v (peak t i) (peak t j) := by
  calc
    _ = ∑ t, chord 4 u v (peak t i) (peak t j) := by
      rw [chord_sum _ (fun t => peak t i) (fun t => peak t j) _ _ _
        _ (peak_sum i) (peak_sum j),Finset.card_fin]
      norm_num
    _ ≤ _ := Finset.sum_le_sum fun t _ => peak_line _ _ _ _ (peak_sign t i) (peak_sign t j)

/-- The nonnegative extra term for two positive reports is needed even
if the branch output is outside the interval of possible targets. -/
private theorem triples_branch (i j : Site) (u v : ℝ) :
    32 + 26*u ≤ ∑ S ∈ triples, branch 2 u v (signField S i) (signField S j) := by
  have he (S : Finset Site) (k : Site) : signField S k = 1 ↔ k ∉ S := by
    by_cases h : k ∈ S <;> norm_num [h,signField]
  have hl := Finset.sum_le_sum (s := triples) (fun S _ =>
    triple_line _ _ u v (signField_sign S i) (signField_sign S j))
  simp_rw [he] at hl
  rw [Finset.sum_add_distrib,chord_sum _ (fun S => signField S i)
    (fun S => signField S j) _ _ _ _ (triple_sum i) (triple_sum j),
    triple_count,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hm : (20:ℝ) ≤ (triples.filter (fun S => i ∉ S ∧ j ∉ S)).card := by
    exact_mod_cast triple_both i j
  have ht : 0 ≤ |2-u| + u - 2 := by linarith only [le_abs_self (2-u)]
  linarith only [hl,mul_le_mul_of_nonneg_right hm ht,neg_le_abs (2-u)]

private theorem weighted_branch (i j : Site) (u v : ℝ) :
    240 ≤ 13 * (∑ t, branch 4 u v (peak t i) (peak t j)) +
      ∑ S ∈ triples, branch 2 u v (signField S i) (signField S j) := by
  linarith only [peaks_branch i j u v,triples_branch i j u v]

private abbrev Rule := (Cell 4 4 → ℝ) → ℝ

private def orient (p : Cell 4 4) (x : ℝ) : ℝ := if p.2.val < 2 then x else -x

private theorem read_one {a : Rule} (h : Reads 1 a) :
    ∃ j : Site, ∃ f : ℝ → ℝ, ∀ r : Site → ℝ, a (mirror r) = f (r j) := by
  rw [Reads] at h
  rcases h with hc|⟨p,g,hg,hs⟩
  · exact ⟨(0,0),fun _ => a 0,fun _ => hc _ _⟩
  · refine ⟨halfMap p, fun x => g (orient p x) 0, fun r => ?_⟩
    rw [hs]
    have hh := hg (mirror r p)
    rw [Reads] at hh
    exact hh _ 0

private theorem read_two {a : Rule} {k : ℕ} (hk : k ≤ 2) (h : Reads k a) :
    ∃ i j l : Site, ∃ f g : ℝ → ℝ, ∀ r : Site → ℝ,
      (r i = 1 → a (mirror r) = f (r j)) ∧
      (r i = -1 → a (mirror r) = g (r l)) := by
  have ha : Reads 2 a := by
    have hn : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hn with rfl|rfl|rfl
    · rw [Reads]
      exact Or.inl h
    · rw [Reads]
      exact Or.inr ⟨(0,0), fun _ => a, fun _ => h, fun _ => rfl⟩
    · exact h
  rw [Reads] at ha
  rcases ha with hc|⟨p,b,hb,hs⟩
  · exact ⟨(0,0),(0,0),(0,0),fun _ => a 0,fun _ => a 0,fun _ =>
      ⟨fun _ => hc _ _, fun _ => hc _ _⟩⟩
  · obtain ⟨j,f,hf⟩ := read_one (hb (orient p 1))
    obtain ⟨l,g,hg⟩ := read_one (hb (orient p (-1)))
    refine ⟨halfMap p,j,l,f,g,fun r => ?_⟩
    rw [hs,show mirror r p = orient p (r (halfMap p)) from rfl]
    exact ⟨fun hx => by rw [hx,hf],fun hx => by rw [hx,hg]⟩

private def pair (a : Rule) (r : Site → ℝ) :=
  loss A a (mirror r) + loss A a (-(mirror r))

private theorem rev_abs (x y : ℝ) : |x + y| = |-x - y| := by
  rw [← abs_neg (-x-y)]
  congr 1
  ring

private theorem pair_eq {a : Rule} {i j l : Site} {f g : ℝ → ℝ}
    (h : ∀ r : Site → ℝ, (r i = 1 → a (mirror r) = f (r j)) ∧
      (r i = -1 → a (mirror r) = g (r l))) {r : Site → ℝ}
    (hr : ∀ p, r p = 1 ∨ r p = -1) {F : ℝ} (ht : total A (mirror r) = F) :
    pair a r = branch F (f 1) (f (-1)) (r i) (r j) +
      branch F (-(g (-1))) (-(g 1)) (r i) (r l) := by
  have he : -(mirror r) = mirror (-r) := by
    funext p
    simp only [mirror,Pi.neg_apply]
    split <;> rfl
  have hn : total A (-(mirror r)) = -F := by
    rw [← ht]
    simp only [total,Pi.neg_apply,Finset.sum_neg_distrib]
  rw [pair,loss,loss,ht,hn,he]
  rcases hr i with hi|hi
  · rw [(h r).1 hi,(h (-r)).2 (by simp [hi])]
    rcases hr j with hj|hj <;> rcases hr l with hl|hl <;>
      norm_num [branch,hi,hj,hl,rev_abs]
  · rw [(h r).2 hi,(h (-r)).1 (by simp [hi]),add_comm]
    rcases hr j with hj|hj <;> rcases hr l with hl|hl <;>
      norm_num [branch,hi,hj,hl,rev_abs,abs_sub_comm]

/-- A single fixed prior works for arbitrary two-read real-valued rules. -/
private theorem hard {a : Rule} {k : ℕ} (hk : k ≤ 2) (ha : Reads k a) :
    480 ≤ 13 * (∑ t, pair a (peak t)) + ∑ S ∈ triples, pair a (signField S) := by
  obtain ⟨i,j,l,f,g,h⟩ := read_two hk ha
  have hp (t : Fin 4) := pair_eq h (peak_sign t) (peak_input t).2
  have hs := Finset.sum_congr (s₁ := triples) rfl
    (fun S hS => pair_eq h (signField_sign S) (triple_input S hS).2)
  simp_rw [hp]
  rw [hs,Finset.sum_add_distrib,Finset.sum_add_distrib]
  linarith only [weighted_branch i j (f 1) (f (-1)),
    weighted_branch i l (-(g (-1))) (-(g 1))]

theorem lower {k : ℕ} {D : ℝ} (hk : k ≤ 2) (h : RandomCan G A k D) : 20/9 ≤ D := by
  obtain ⟨Ω,inst,μ,a,hμ,h1,ha,hd⟩ := h
  have budget (r : Site → ℝ) (hr : Input G (mirror r)) :
      (∑ t, μ t * pair (a t) r) ≤ D+D := by
    simp only [pair,mul_add,Finset.sum_add_distrib]
    exact add_le_add (hd _ hr) (hd _ hr.neg)
  have hp := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => budget (peak j) (peak_input j).1)
  have hq := Finset.sum_le_sum (s := triples)
    (fun S hS => budget (signField S) (triple_input S hS).1)
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at hp
  rw [Finset.sum_comm,Finset.sum_const,triple_count,nsmul_eq_mul] at hq
  norm_num only [Nat.cast_ofNat] at hp hq
  have hl := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_left (hard hk (ha t)) (hμ t))
  rw [← Finset.sum_mul,h1,one_mul] at hl
  simp only [mul_add, mul_left_comm (μ _) (13:ℝ),Finset.sum_add_distrib,
    Finset.mul_sum] at hl
  have hw := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 13)
  simp only [Finset.mul_sum] at hw
  linarith only [hl,hw,hq]

end Four

/-- Minimax lower bound for two adaptive reads, including repeated sites. -/
theorem four_risk_lower {k : ℕ} {D : ℝ} (hk : k ≤ 2)
    (h : RandomCan (unitGrid 4 4) (slab 4 4 2) k D) : 20/9 ≤ D :=
  Four.lower hk h

theorem four_lower {k : ℕ} (h : RandomCan (unitGrid 4 4) (slab 4 4 2) k 2) : 3 ≤ k := by
  by_contra! ht
  have := four_risk_lower (by omega : k ≤ 2) h
  norm_num at this

end Kasumi.Grid
#print axioms Kasumi.Grid.four_risk_lower
#print axioms Kasumi.Grid.four_lower
