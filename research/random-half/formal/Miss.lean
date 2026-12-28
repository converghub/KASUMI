import Risk
import ConeBase
import TreeOps

/-! A path can intersect at most k members of a disjoint family. -/
noncomputable section
namespace Kasumi
open OrderLaw.Oracle Finset
variable {V E I : Type} [DecidableEq V] [Fintype E] [Fintype I] [DecidableEq I]

theorem disjoint_miss {G : Net V E} {A : Finset V} {k : ℕ} {C D : ℝ}
    (h : RandomCan G A k D) (p : V → I) (r : I → V → ℝ)
    (hi : ∀ j, Input G (r j)) (ht : ∀ j, total A (r j) = C)
    (hz : ∀ j i, p i ≠ j → r j i = 0) (hc : 0 ≤ C) :
    ((Fintype.card I:ℝ) - k)*C ≤ Fintype.card I * D := by
  obtain ⟨Ω,inst,μ,a,hμ,h1,ha,he⟩ := h
  let L (j : I) (s : Ω) := loss A (a s) (r j) + loss A (a s) (-(r j))
  have upper (j : I) : (∑ s, μ s * L j s) ≤ D+D := by
    simp only [L,mul_add,sum_add_distrib]
    exact add_le_add (he _ (hi j)) (he _ (hi j).neg)
  have lower (s : Ω) : 2 * ((Fintype.card I:ℝ) - k) * C ≤ ∑ j, L j s := by
    obtain ⟨S,hS,hp⟩ := path (ha s) 0
    have miss (j : I) (hj : j ∉ S.image p) : 2 * C ≤ L j s := by
      have hidden : ∀ i ∈ S, r j i = 0 :=
        fun i h => hz _ _ (fun e => hj (mem_image.mpr ⟨i,h,e⟩))
      have hn : total A (-(r j)) = -C := by
        rw [← ht j]; simp [total,sum_neg_distrib]
      unfold L loss
      rw [ht,hn,hp _ hidden,hp (-(r j)) (fun i hi => by simp [hidden i hi])]
      linarith only [le_abs_self (C - a s 0),neg_le_abs (-C - a s 0)]
    have heach (j : I) : 2*C ≤ L j s + if j ∈ S.image p then 2*C else 0 := by
      split
      · exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
      · rename_i hj; simpa using miss j hj
    have hall := sum_le_sum (s := univ) fun j _ => heach j
    rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,
      sum_ite_mem _ _ (fun _ => 2*C),univ_inter,sum_const,nsmul_eq_mul] at hall
    have hb : ((S.image p).card:ℝ) ≤ k := Nat.cast_le.mpr (card_image_le.trans hS)
    linarith only [hall,mul_le_mul_of_nonneg_right hb hc]
  have hh := sum_le_sum (s := univ) fun s _ => mul_le_mul_of_nonneg_left (lower s) (hμ s)
  rw [← sum_mul,h1,one_mul] at hh
  simp only [mul_sum] at hh
  rw [sum_comm] at hh
  have hl := hh.trans (sum_le_sum fun j _ => upper j)
  rw [sum_const,card_univ,nsmul_eq_mul] at hl
  linarith only [hl]

namespace Grid
theorem stream_budget {m k : ℕ} {D : ℝ} (hm : 0 < m)
    (h : RandomCan (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) k D) :
    2*((m:ℝ)-k) ≤ D := by
  let p : Cell (2*m) (2*m) → Fin m := fun i =>
    ⟨if i.2.val < m then i.2.val else i.2.val-m,by split <;> omega⟩
  have hinput (j : Fin m) : Input (unitGrid (2*m) (2*m)) (spike m j) := by
    refine ⟨spike_fits hm j,fun i => ?_⟩
    unfold spike; split_ifs <;> simp
  have hz (j : Fin m) (i) (hne : p i ≠ j) : spike m j i = 0 := by
    simp only [p,ne_eq,Fin.ext_iff] at hne
    simp only [spike]
    split_ifs at * <;> first | omega | rfl
  have t := disjoint_miss h p (spike m) hinput (spike_total hm) hz (by positivity)
  rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at t
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  linarith only [t]

theorem miss_half {m k : ℕ} (hm : 0 < m)
    (h : RandomCan (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) k m) : m ≤ 2*k := by
  have hl : (m:ℝ) ≤ 2*k := by linarith only [stream_budget hm h]
  exact_mod_cast hl

end Grid
end Kasumi
#print axioms Kasumi.disjoint_miss
#print axioms Kasumi.Grid.miss_half
