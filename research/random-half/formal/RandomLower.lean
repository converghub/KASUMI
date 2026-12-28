import Lottery
import HardFlows
import CappedThreshold

/-! One sample has an exact minimax value for finite lotteries.
A pair of balanced inputs and m pairs of streams are a common hard
distribution for all deterministic depth-one algorithms. -/
noncomputable section
namespace Kasumi
open OrderLaw.Oracle (Reads)

variable {V : Type}

private theorem single_read {a : (V → ℝ) → ℝ} (ha : Reads 1 a) (v : V) :
    ∃ i, ∀ r u, r i = u i → a r = a u := by
  rw [Reads] at ha
  rcases ha with h|⟨i,g,hg,he⟩
  · exact ⟨v,fun r u _ => h r u⟩
  · refine ⟨i,fun r u h => ?_⟩
    rw [he,he,h]
    have ht := hg (u i)
    rw [Reads] at ht
    exact ht r u

private def pairLoss (A : Finset V) (a : (V → ℝ) → ℝ) (r : V → ℝ) :=
  loss A a r + loss A a (-r)

private theorem total_neg (A : Finset V) (r : V → ℝ) : total A (-r) = -total A r := by
  simp only [total,Pi.neg_apply,Finset.sum_neg_distrib]

private theorem miss {A : Finset V} {r : V → ℝ} {a : (V → ℝ) → ℝ}
    (h : a r = a (-r)) : 2*total A r ≤ pairLoss A a r := by
  unfold pairLoss loss
  rw [total_neg,h]
  linarith only [le_abs_self (total A r - a (-r)), neg_le_abs (-total A r - a (-r))]

private theorem hit {A : Finset V} {r b : V → ℝ} {a : (V → ℝ) → ℝ}
    (hb : total A b = 0) (hp : a r = a b) (hn : a (-r) = a (-b)) :
    2*total A r ≤ pairLoss A a r + pairLoss A a b := by
  unfold pairLoss loss
  rw [total_neg,total_neg,hb,neg_zero,hp,hn]
  linarith only [le_abs_self (total A r - a b), neg_le_abs (-total A r - a (-b)),
    neg_le_abs (0 - a b),le_abs_self (0 - a (-b))]

namespace Grid
variable {m : ℕ}

private theorem unique_column (i : Cell (2*m) (2*m)) :
    ∃ j : Fin m, |spike m j i| = 1 ∧ ∀ l : Fin m, j ≠ l → spike m l i = 0 := by
  by_cases hi : i.2.val < m
  · refine ⟨⟨i.2.val,hi⟩,by simp [spike],?_⟩
    intro l hl
    simp only [Fin.ext_iff, ne_eq] at hl
    simp [spike,hl,show i.2.val ≠ l.val + m by omega]
  · refine ⟨⟨i.2.val-m,by omega⟩,?_,?_⟩
    · simp [spike,show i.2.val ≠ i.2.val-m by omega, Nat.sub_add_cancel (by omega : m ≤ i.2.val)]
    intro l hl
    simp only [Fin.ext_iff, ne_eq] at hl
    simp [spike,show i.2.val ≠ l.val by omega,show i.2.val ≠ l.val + m by omega]

private theorem hard_sum (hm : 0 < m) {b : Cell (2*m) (2*m) → ℝ}
    (hb : ∀ i, |b i| = 1) (hb0 : total (slab (2*m) (2*m) m) b = 0)
    {a : (Cell (2*m) (2*m) → ℝ) → ℝ} (ha : Reads 1 a) :
    let A := slab (2*m) (2*m) m
    (m:ℝ)*(2*((2*m : ℕ):ℝ)) ≤ (∑ j, pairLoss A a (spike m j)) + pairLoss A a b := by
  intro A
  obtain ⟨i,hi⟩ := single_read ha (⟨0,by omega⟩,⟨0,by omega⟩)
  obtain ⟨j,hj,hj'⟩ := unique_column i
  have each (l : Fin m) : 2*((2*m : ℕ):ℝ) ≤
      pairLoss A a (spike m l) + if j = l then pairLoss A a b else 0 := by
    rw [← spike_total hm l]
    by_cases he : j = l
    · subst l
      rw [if_pos rfl]
      rcases abs_eq_abs.mp (hj.trans (hb i).symm) with h|h
      · exact hit hb0 (hi _ _ h) (hi _ _ (congrArg Neg.neg h))
      · have h0 : total A (-b) = 0 := by rw [total_neg,hb0,neg_zero]
        have t := hit h0 (hi (spike m j) (-b) h) (hi _ _ (congrArg Neg.neg h))
        rwa [show pairLoss A a (-b) = pairLoss A a b by
          unfold pairLoss; rw [neg_neg,add_comm]] at t
    · rw [if_neg he,add_zero]
      exact miss (hi _ _ (by simp [hj' l he]))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
  rwa [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,Finset.sum_add_distrib,
    Fintype.sum_ite_eq] at hs

theorem random_lower {D : ℝ} (hm : 0 < m)
    (h : RandomCan (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) 1 D) :
    shrink m ((2*m : ℕ):ℝ) ≤ D := by
  let G := unitGrid (2*m) (2*m)
  let A := slab (2*m) (2*m) m
  obtain ⟨Ω,inst,μ,a,hμ,h1,ha,hd⟩ := h
  obtain ⟨f,hf,hb,hb0⟩ := balanced_fits hm
  let b := div G f
  have hin : Input G b := ⟨⟨f,hf,rfl⟩,fun i => (hb i).le⟩
  have hh (j : Fin m) : Input G (spike m j) := by
    refine ⟨spike_fits hm j,fun i => ?_⟩
    unfold spike; split_ifs <;> simp
  have hpair (r) (hr : Input G r) : (∑ t, μ t * pairLoss A (a t) r) ≤ D+D := by
    simp only [pairLoss,mul_add,Finset.sum_add_distrib]
    exact add_le_add (hd r hr) (hd (-r) hr.neg)
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    mul_le_mul_of_nonneg_left (hard_sum hm hb hb0 (ha t)) (hμ t))
  change (∑ t, μ t*((m:ℝ)*(2*((2*m : ℕ):ℝ)))) ≤
    ∑ t, μ t*((∑ j, pairLoss A (a t) (spike m j)) + pairLoss A (a t) b) at lower
  rw [← Finset.sum_mul,h1,one_mul] at lower
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum] at lower
  rw [Finset.sum_comm] at lower
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpair _ (hh j))
  rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at upper
  rw [shrink,div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)]
  linarith only [lower,upper,hpair _ hin]

theorem random_one (hm : 0 < m) :
    IsLeast {D | RandomCan (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) 1 D}
      (shrink m ((2*m : ℕ):ℝ)) := by
  refine ⟨?_, fun _ h => random_lower hm h⟩
  have hc : cut (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) = ((2*m : ℕ):ℝ) := by
    rw [unitGrid,slab_cut zero_le_one zero_le_one hm (by omega),mul_one]
  rw [← hc]
  apply random_upper
  · rw [slab_card (by omega)]; positivity
  · rw [hc,slab_card (by omega),Nat.cast_mul,mul_comm]

end Grid
end Kasumi
#print axioms Kasumi.Grid.random_lower
#print axioms Kasumi.Grid.random_one
