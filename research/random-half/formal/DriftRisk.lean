import DriftCost

noncomputable section
namespace Kasumi.Grid.Deep.Tide.Profile
open Finset Real Large Extra

open Extra.Multi Large.Cert

variable {I V E Ω : Type} [DecidableEq I] [Fintype I]
  [DecidableEq V] [Fintype E] [Fintype Ω]
  {G : Net V E} {B : Finset V} {q k m : ℕ} {D u v J L scale ρ : ℝ}
  {r : Finset I → V → ℝ} {f : I → ℝ} {b : ℝ} {s : Book}
  {δ : ℕ → ℝ} {P : ℕ → ℕ}

def ExactCost (v D J L scale : ℝ) (m : ℕ) (δ : ℕ → ℝ) (P : ℕ → ℕ) :=
  ∀ x, scale*(D+(v*(delta x m:ℝ)+J+(v*m+J)-D)*δ x+L) = P x

omit [DecidableEq I] in
/-- A price can be assigned separately to each population before averaging.
No assumption that the resulting profile is increasing or convex is needed. -/
theorem aggregate (hv : 0 ≤ v) (hJ : 0 ≤ J) (hD : D ≤ v*m+J)
    (ha : ∀ i ∈ s, Ready G B r f b (δ i.x) v J L q m i.x)
    (hc : ExactCost v D J L scale m δ P) (hscale : 0 < scale)
    (μ : Ω → ℝ) (g : Ω → (V → ℝ) → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (he : ∀ x, Input G x → (∑ i, μ i * loss B (g i) x) ≤ D) :
    scale * (∑ i, μ i * Multi.total
      (weigh f b q univ (fun A => clip (v*m+J) (g i (r A)))) s) ≤
        charge P (sample (Fintype.card I) q s) := by
  induction s with
  | nil => simp [Multi.total,charge,sample]
  | cons a s ih =>
    obtain ⟨hx,hp,hz⟩ := ha a (by simp)
    have ht := slab_cost hp hz hJ (add_le_add_right (cap _ _ hv hx) J) hD μ g hμ h1 he
    rw [center _ _ hv] at ht
    have hs := mul_le_mul_of_nonneg_left ht hscale.le
    rw [mul_left_comm scale _ (_+L),hc a.x] at hs
    specialize ih (fun i h => ha _ (List.mem_cons_of_mem _ h))
    simp only [Multi.total,weigh,mul_add (μ _),sum_add_distrib,mul_left_comm (μ _) (a.w:ℝ),
      ← mul_sum,sample,List.map_cons,charge,Nat.cast_add,Nat.cast_mul] at ih ⊢
    linarith only [ih,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg a.w)]

variable {n j d a₀ a₁ a₂ a₃ a₄ : ℕ} {t : ℕ → ℕ}

theorem barrier (hu : 0 ≤ u) (hv : 0 ≤ v) (hJ : 0 ≤ J) (hD : D ≤ v*m+J)
    (hr : OneSign r) (hn : Fintype.card I = n) (hkn : 1000+k ≤ n) (hq : k ≤ q)
    (hs : ∀ i ∈ s, i.x ≤ 2*m ∧ q+i.x+k ≤ n)
    (ha : ∀ x ≤ 2*m, Ready G B r f b (δ x) v J L q m x)
    (hrem : Remains univ f k u) (hro : Spread.Robust univ f k ρ) (hscale : 0 < scale)
    (hc : ExactCost v D J L scale m δ P)
    (h3 : scale*u = a₃) (h4 : scale*ρ = a₄)
    (hj : j+d ≤ k) (hx : verify n q k j d P a₃ a₄ s t = true) :
    ¬RandomCan G B k D := by
  rintro ⟨Ω,io,μ,g,hμ,h1,hg,he⟩
  have hb := aggregate hv hJ hD (s:=s) (fun i hi => ha _ (hs i hi).1)
    hc hscale μ g hμ h1 he
  have ht := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (Spread.weighted_tree univ f b s t (by rwa [card_univ,hn]) hq
      ((hg i).map (clip (v*m+J))) hr hu hrem hro) (hμ i)
  simp only [card_univ,← sum_mul,h1,one_mul] at ht
  have hl := (mul_le_mul_of_nonneg_left ht hscale.le).trans hb
  rw [hn,mul_add,← mul_assoc scale,h3,← mul_assoc scale,h4] at hl
  simp only [verify,seed_eq,decide_eq_true_eq] at hx
  have he' := hx.trans_le (Nat.add_le_add
    (Nat.mul_le_mul_left a₃ (Multi.bill_le s t hq (fun i hi => (hs i hi).2) hj))
    (Nat.mul_le_mul_left a₄ (Spread.bill_le s t hq (fun i hi => (hs i hi).2) hj)))
  exact (not_le_of_gt he') (by exact_mod_cast hl)

theorem cost_exact (h0 : scale*(D+L) = a₀)
    (h1 : scale*(v*43+2*J-D)/denBill = a₁)
    (h2 : scale*v/denBill = a₂) :
    ExactCost v D J L scale 43 rate (cost a₀ a₁ a₂) := by
  intro x
  unfold cost rate
  push_cast
  rw [← h0,← h1,← h2]
  ring

end Kasumi.Grid.Deep.Tide.Profile
#print axioms Kasumi.Grid.Deep.Tide.Profile.aggregate
#print axioms Kasumi.Grid.Deep.Tide.Profile.barrier
#print axioms Kasumi.Grid.Deep.Tide.Profile.cost_exact
