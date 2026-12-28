import DeepFloorSlab

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Multi
variable {I V E Ω : Type} [DecidableEq I] [Fintype I]
  [DecidableEq V] [Fintype E] [Fintype Ω]
  {G : Net V E} {B : Finset V} {p q k m : ℕ} {C F D δ u v J L : ℝ} {r : Finset I → V → ℝ}
  {f : I → ℝ} {b : ℝ} {s : Book}


def price (v D δ J L : ℝ) (m : ℕ) (r : Totals) :=
  (D+(v*m+2*J-D)*δ+L)*r.count + v*δ*r.cost

def Ready (G : Net V E) (B : Finset V) (r : Finset I → V → ℝ)
    (f : I → ℝ) (b δ v J L : ℝ) (q m x : ℕ) :=
  x ≤ 2*m ∧ Slab G B r (q+x) f b δ ∧ Tail (q+x) f b (target v m x) J L

omit [DecidableEq I] in
theorem aggregate (hv : 0 ≤ v) (hJ : 0 ≤ J) (hD : D ≤ v*m+J)
    (ha : ∀ i ∈ s, Ready G B r f b δ v J L q m i.x)
    (μ : Ω → ℝ) (g : Ω → (V → ℝ) → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (he : ∀ x, Input G x → (∑ i, μ i * loss B (g i) x) ≤ D) :
    (∑ i, μ i * Multi.total
      (weigh f b q univ (fun A => clip (v*m+J) (g i (r A)))) s) ≤
        price v D δ J L m (count m (sample (Fintype.card I) q s)) := by
  induction s with
  | nil => simp [Multi.total,price,sample,count]
  | cons a s ih =>
    obtain ⟨hx,hp,hz⟩ := ha a (by simp)
    have ht := slab_cost hp hz hJ (add_le_add_right (cap _ _ hv hx) J) hD μ g hμ h1 he
    rw [center _ _ hv] at ht
    specialize ih (fun i h => ha _ (List.mem_cons_of_mem _ h))
    simp only [Multi.total,weigh,mul_add (μ _),sum_add_distrib,mul_left_comm (μ _) (a.w:ℝ),
      ← mul_sum,sample,List.map_cons,count,price,join,item,
      Nat.cast_add,Nat.cast_mul] at ih ⊢
    linarith only [ih,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg a.w)]

theorem bound (h : RandomCan G B k D) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hJ : 0 ≤ J) (hD : D ≤ v*m+J)
    (hr : OneSign r) (hn : k < Fintype.card I) (hq : k ≤ q)
    (ha : ∀ i ∈ s, Ready G B r f b δ v J L q m i.x)
    (hrem : Remains univ f k u) (t : ℕ → ℕ) :
    u * posterior (Fintype.card I) q k s t ≤
      price v D δ J L m (count m (sample (Fintype.card I) q s)) := by
  obtain ⟨Ω,io,μ,g,hμ,h1,hg,he⟩ := h
  have hb := aggregate hv hJ hD ha μ g hμ h1 he
  have ht := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (weighted_tree univ f b s t (by rwa [card_univ]) hq ((hg i).map (clip (v*m+J)))
      hr hu hrem) (hμ i)
  simp only [card_univ,← sum_mul,h1,one_mul] at ht
  exact ht.trans hb

variable {n j d a₀ a₁ a₂ : ℕ} {t : ℕ → ℕ} {scale : ℝ}

theorem strict (hscale : 0 < scale)
    (h0 : scale*(D+(v*m+2*J-D)*δ+L) = a₀) (h1 : scale*(v*δ) = a₁) (h2 : scale*u = a₂)
    (hq : k ≤ q) (hs : ∀ b ∈ s, q+b.x+k ≤ n) (hj : j+d ≤ k)
    (hx : verify n q k j d m a₀ a₁ a₂ s t = true) :
    price v D δ J L m (count m (sample n q s)) < u*posterior n q k s t := by
  simp only [verify,seed_eq,decide_eq_true_eq] at hx
  have ht := hx.trans_le (Nat.mul_le_mul_left a₂ (bill_le s t hq hs hj))
  by_contra! he
  have hl := mul_le_mul_of_nonneg_left he hscale.le
  rw [price,mul_add,← mul_assoc scale,← mul_assoc scale,← mul_assoc scale,h0,h1,h2] at hl
  exact (not_le_of_gt ht) (by exact_mod_cast hl)

theorem barrier (hu : 0 ≤ u) (hv : 0 ≤ v) (hJ : 0 ≤ J) (hD : D ≤ v*m+J)
    (hr : OneSign r) (hn : Fintype.card I = n) (hkn : k < n) (hq : k ≤ q)
    (hs : ∀ i ∈ s, i.x ≤ 2*m ∧ q+i.x+k ≤ n)
    (ha : ∀ x ≤ 2*m, Ready G B r f b δ v J L q m x)
    (hrem : Remains univ f k u) (hscale : 0 < scale)
    (h0 : scale*(D+(v*m+2*J-D)*δ+L) = a₀) (h1 : scale*(v*δ) = a₁) (h2 : scale*u = a₂)
    (hj : j+d ≤ k) (hx : verify n q k j d m a₀ a₁ a₂ s t = true) :
    ¬RandomCan G B k D := by
  intro h
  have ht := bound h hu hv hJ hD hr (by rwa [hn]) hq
    (s:=s) (fun i hi => ha _ (hs i hi).1) hrem t
  rw [hn] at ht
  exact not_le_of_gt (strict hscale h0 h1 h2 hq (fun i hi => (hs i hi).2) hj hx) ht

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.barrier
