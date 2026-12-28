import DeepFloorBranch
import DeepFloorBarrier

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Multi
variable {I V E Ω : Type} [DecidableEq I] [Fintype I]
  [DecidableEq V] [Fintype E] [Fintype Ω]
  {G : Net V E} {B : Finset V} {p q k m : ℕ} {C F D δ u v J L : ℝ} {r : Finset I → V → ℝ}
  {f : I → ℝ} {b ρ : ℝ} {s : Book}



theorem bound (h : RandomCan G B k D) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hJ : 0 ≤ J) (hD : D ≤ v*m+J)
    (hr : OneSign r) (hn : 1000+k ≤ Fintype.card I) (hq : k ≤ q)
    (ha : ∀ i ∈ s, Ready G B r f b δ v J L q m i.x)
    (hrem : Remains univ f k u) (hro : Robust univ f k ρ) (t : ℕ → ℕ) :
    u * posterior (Fintype.card I) q k s t + ρ*total (Fintype.card I) q k s t ≤
      price v D δ J L m (count m (sample (Fintype.card I) q s)) := by
  obtain ⟨Ω,io,μ,g,hμ,h1,hg,he⟩ := h
  have hb := aggregate hv hJ hD ha μ g hμ h1 he
  have ht := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (weighted_tree univ f b s t (by rwa [card_univ]) hq ((hg i).map (clip (v*m+J)))
      hr hu hrem hro) (hμ i)
  simp only [card_univ,← sum_mul,h1,one_mul] at ht
  exact ht.trans hb

variable {n j d a₀ a₁ a₂ a₃ : ℕ} {t : ℕ → ℕ} {scale : ℝ}

def verify (n q k j d m a b c z : ℕ) (s : Book) (t : ℕ → ℕ) :=
  let w := count m (seed n q s)
  decide (a*w.count + b*w.cost < c*Multi.bill n q k j d s t + z*bill n q k j d s t)

theorem strict (hscale : 0 < scale)
    (h0 : scale*(D+(v*m+2*J-D)*δ+L) = a₀) (h1 : scale*(v*δ) = a₁) (h2 : scale*u = a₂) (h3 : scale*ρ = a₃)
    (hq : k ≤ q) (hs : ∀ b ∈ s, q+b.x+k ≤ n) (hj : j+d ≤ k)
    (hx : verify n q k j d m a₀ a₁ a₂ a₃ s t = true) :
    price v D δ J L m (count m (sample n q s)) < u*posterior n q k s t + ρ*total n q k s t := by
  simp only [verify,seed_eq,decide_eq_true_eq] at hx
  have ht := hx.trans_le (Nat.add_le_add (Nat.mul_le_mul_left a₂ (Multi.bill_le s t hq hs hj))
    (Nat.mul_le_mul_left a₃ (bill_le s t hq hs hj)))
  by_contra! he
  have hl := mul_le_mul_of_nonneg_left he hscale.le
  rw [price,mul_add,mul_add,← mul_assoc scale,h2,← mul_assoc scale,h3,
    ← mul_assoc scale,h0,← mul_assoc scale,h1] at hl
  exact (not_le_of_gt ht) (by exact_mod_cast hl)

theorem barrier (hu : 0 ≤ u) (hv : 0 ≤ v) (hJ : 0 ≤ J) (hD : D ≤ v*m+J)
    (hr : OneSign r) (hn : Fintype.card I = n) (hkn : 1000+k ≤ n) (hq : k ≤ q)
    (hs : ∀ i ∈ s, i.x ≤ 2*m ∧ q+i.x+k ≤ n)
    (ha : ∀ x ≤ 2*m, Ready G B r f b δ v J L q m x)
    (hrem : Remains univ f k u) (hro : Robust univ f k ρ) (hscale : 0 < scale)
    (h0 : scale*(D+(v*m+2*J-D)*δ+L) = a₀) (h1 : scale*(v*δ) = a₁) (h2 : scale*u = a₂) (h3 : scale*ρ = a₃)
    (hj : j+d ≤ k) (hx : verify n q k j d m a₀ a₁ a₂ a₃ s t = true) :
    ¬RandomCan G B k D := by
  intro h
  have ht := bound h hu hv hJ hD hr (by rwa [hn]) hq
    (s:=s) (fun i hi => ha _ (hs i hi).1) hrem hro t
  rw [hn] at ht
  exact not_le_of_gt (strict hscale h0 h1 h2 h3 hq (fun i hi => (hs i hi).2) hj hx) ht


end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.strict
#print axioms Kasumi.Grid.Deep.Spread.barrier
