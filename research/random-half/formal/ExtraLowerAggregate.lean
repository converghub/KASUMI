import ExtraLowerCases

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Multi
open Cert


/- For an exceptional set the maximum clipped loss is charged separately
   at each population. This exploits the smaller losses near the centre. -/
variable {I V E Ω : Type} [DecidableEq I] [Fintype I]
  [DecidableEq V] [Fintype E] [Fintype Ω]
  {G : Net V E} {B : Finset V} {p q k : ℕ} {C F D δ : ℝ} {r : Finset I → V → ℝ}

omit [DecidableEq I] in
theorem sharp_cost (h : Plate G B r p F δ) (hF : |F| ≤ C) (hD : D ≤ |F|+C)
    (μ : Ω → ℝ) (g : Ω → (V → ℝ) → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (he : ∀ x, Input G x → (∑ i, μ i * loss B (g i) x) ≤ D) :
    (∑ i, μ i * mass univ p (fun A => |F - clip C (g i (r A))|)) ≤
      (Fintype.card I).choose p * (D + (|F|+C-D)*δ) := by
  obtain ⟨bill,hb,h⟩ := h
  have hx (A : Finset I) (hA : A ∈ powersetCard p univ) :
      ∑ i, μ i * |F - clip C (g i (r A))| ≤ D + (|F|+C-D)*bill A := by
    obtain ⟨hn,hi⟩ := h A (mem_powersetCard.mp hA).2
    rcases lt_or_ge (bill A) 1 with h'|h'
    · obtain ⟨ht,hr⟩ := hi h'
      refine le_trans ?_ (le_add_of_le_of_nonneg (he _ hr) (mul_nonneg (sub_nonneg.mpr hD) hn))
      apply sum_le_sum
      intro i _
      unfold loss
      rw [ht]
      exact mul_le_mul_of_nonneg_left (clip_loss hF _) (hμ i)
    calc
      _ ≤ ∑ i, μ i * (|F|+C) := by
        apply sum_le_sum
        intro i _
        refine mul_le_mul_of_nonneg_left ?_ (hμ i)
        exact (abs_sub _ _).trans (add_le_add le_rfl
          (clip_bound ((abs_nonneg _).trans hF) _))
      _ ≤ _ := by
        rw [← sum_mul,h1,one_mul]
        linarith only [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hD)]
  unfold mass at *
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum hx).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hD)]

variable {u : ℝ} {m : ℕ} {s : Book}

def price (u D δ : ℝ) (m : ℕ) (r : Totals) :=
  (D+(u*m-D)*δ)*r.count + u*δ*r.cost

theorem cap (x m : ℕ) (hu : 0 ≤ u) (hx : x ≤ 2*m) :
    |target u m x| ≤ u*m := by
  rw [target,abs_mul,abs_of_nonneg hu]
  apply mul_le_mul_of_nonneg_left _ hu
  have h : (x:ℝ) ≤ 2*m := by exact_mod_cast hx
  rw [abs_le]
  constructor <;> linarith only [Nat.cast_nonneg (α:=ℝ) x,h]

theorem center (x m : ℕ) (hu : 0 ≤ u) :
    |target u m x| = u*(delta x m:ℝ) := by
  rw [target,abs_mul,abs_of_nonneg hu,delta_cast]

omit [DecidableEq I] in
theorem aggregate (hu : 0 ≤ u) (hD : D ≤ u*m)
    (ha : ∀ b ∈ s, b.x ≤ 2*m ∧ Plate G B r (q+b.x) (target u m b.x) δ)
    (μ : Ω → ℝ) (g : Ω → (V → ℝ) → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (he : ∀ x, Input G x → (∑ i, μ i * loss B (g i) x) ≤ D) :
    (∑ i, μ i * total
      (risk u m q univ (fun A => clip (u*m) (g i (r A)))) s) ≤
        price u D δ m (count m (sample (Fintype.card I) q s)) := by
  induction s with
  | nil => simp [total,price,sample,count]
  | cons b s ih =>
    obtain ⟨hx,hp⟩ := ha b (by simp)
    have ht := sharp_cost hp (cap _ _ hu hx)
      (hD.trans (le_add_of_nonneg_left (abs_nonneg _))) μ g hμ h1 he
    rw [center _ _ hu] at ht
    specialize ih (fun i h => ha _ (List.mem_cons_of_mem _ h))
    simp only [total,risk,mul_add (μ _),sum_add_distrib,mul_left_comm (μ _) (b.w:ℝ),
      ← mul_sum,sample,List.map_cons,count,price,join,item,
      Nat.cast_add,Nat.cast_mul] at ih ⊢
    linarith only [ih,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg b.w)]

theorem bound (h : RandomCan G B k D) (hu : 0 ≤ u) (hD : D ≤ u*m)
    (hr : OneSign r) (hn : k ≤ Fintype.card I) (hq : k ≤ q)
    (ha : ∀ b ∈ s, b.x ≤ 2*m ∧ Plate G B r (q+b.x) (target u m b.x) δ)
    (t : ℕ → ℕ) :
    u * posterior (Fintype.card I) q k s t ≤
      price u D δ m (count m (sample (Fintype.card I) q s)) := by
  obtain ⟨Ω,io,μ,g,hμ,h1,hg,he⟩ := h
  have hb := aggregate hu hD ha μ g hμ h1 he
  have ht := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (tree (m:=m) univ s t (by rwa [card_univ]) hq ((hg i).map (clip (u*m))) hr hu) (hμ i)
  simp only [card_univ,← sum_mul,h1,one_mul] at ht
  exact ht.trans hb

end Multi

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Multi.bound
