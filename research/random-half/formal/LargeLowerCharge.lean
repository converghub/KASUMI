import LargeLowerMajorant
import Mathlib.Algebra.BigOperators.Field

/-! Two-sided exceptions for signed observations. The bound is invariant under label permutations and cardinality. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

open Real Band
variable {I : Type} [Fintype I] [DecidableEq I]
    {p : ℕ} {t R d : ℝ} {w : I → ℝ}

def signal (w : I → ℝ) (A : Finset I) : ℝ := ∑ i, w i * signs A i

structure Bound (w : I → ℝ) (t R d : ℝ) : Prop where
  large : 5000 ≤ Fintype.card I
  slope : 0 < t
  skew : ∃ σ : I → I, Function.Involutive σ ∧ ∀ i, w (σ i) = -w i
  ready : Phase.Ready (fun i => 2*t*w i) (t*R) d

omit [DecidableEq I] in
theorem Bound.perm (h : Bound w t R d) (e : Equiv.Perm I) :
    Bound (fun i => w (e i)) t R d := by
  obtain ⟨σ,hs,hf⟩ := h.skew
  refine ⟨h.large,h.slope,⟨fun i => e.symm (σ (e i)),?_,?_⟩,?_⟩
  · intro i
    simp [hs (e i)]
  · intro i
    simp [hf]
  intro a ha
  have he : Phase.effort (fun i => 2*t*w (e i)) a = Phase.effort (fun i => 2*t*w i) a :=
    Equiv.sum_comp e (fun i => Tilt.price (Phase.trim a (2*t*w i)/2))
  rw [he]
  exact h.ready a ha

omit [DecidableEq I] in
theorem Bound.zero (h : Bound w t R d) : ∑ i, w i = 0 := by
  obtain ⟨σ,hs,hf⟩ := h.skew
  have he : ∑ i, w (σ i) = ∑ i, w i := Equiv.sum_comp (hs.toPerm σ) w
  simp only [hf,sum_neg_distrib] at he
  linarith only [he]

def fine (x : ℝ) := exp x * Phase.cover x
theorem fine_nonneg (x : ℝ) : 0 ≤ fine x := mul_nonneg (exp_pos _).le (Phase.cover_pos _)

theorem Bound.fee (h : Bound w t R d) (p : ℕ) {u : ℝ} (hu : |u| = t) :
    mass univ p (fun A => fine (u*signal w A - t*R)) ≤
      (Fintype.card I).choose p * ((294/1000)*exp (-d)) := by
  let f := fun i => 2*u*w i
  obtain ⟨σ,hs,hf⟩ := h.skew
  have hn (i : I) : f (σ i) = -f i := by simp only [f,hf,mul_neg]
  have ht : Phase.Ready f (t*R) d := by
    intro a ha
    have he : Phase.effort f a = Phase.effort (fun i => 2*t*w i) a := by
      apply sum_congr rfl
      intro i _
      dsimp only [f]
      rw [← hu]
      rcases le_total 0 u with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h,mul_neg,neg_mul,Phase.trim_neg,neg_div,Tilt.price_neg]
    rw [he]
    exact h.ready a ha
  have hind (A : Finset I) (i : I) : u*(w i * signs A i) =
      (if i ∈ A then f i else 0) - u*w i := by
    unfold signs f
    split <;> ring
  have he (A : Finset I) : u*signal w A = ∑ i ∈ A, f i := by
    rw [signal,mul_sum]
    simp_rw [hind]
    rw [sum_sub_distrib,sum_ite_mem univ A f,univ_inter,← mul_sum univ w u,h.zero,mul_zero,sub_zero]
  simp_rw [he]
  exact Phase.mean hs hn h.large ht p

def charge (w : I → ℝ) (t R : ℝ) (A : Finset I) :=
  fine (t*signal w A-t*R) + fine (-t*signal w A-t*R)

theorem charge_pos (A : Finset I) : 0 ≤ charge w t R A := add_nonneg (fine_nonneg _) (fine_nonneg _)

theorem charge_bound (h : 0 < t) (A : Finset I) (ha : charge w t R A < 1) :
    |signal w A| ≤ R := by
  unfold charge at ha
  have hx {v : ℝ} (hv : fine v < 1) : v < 0 :=
    lt_of_not_ge fun hc => not_le.mpr hv (Phase.majorant hc)
  have hp := hx (lt_of_le_of_lt (le_add_of_nonneg_right (fine_nonneg _)) ha)
  have hn := hx (lt_of_le_of_lt (le_add_of_nonneg_left (fine_nonneg _)) ha)
  rw [sub_neg,neg_mul,← mul_neg] at hn
  rw [sub_neg] at hp
  rw [abs_le']
  exact ⟨(lt_of_mul_lt_mul_left hp h.le).le,(lt_of_mul_lt_mul_left hn h.le).le⟩

theorem Bound.charge_sum (h : Bound w t R d) (p : ℕ) :
    mass univ p (charge w t R) ≤ (Fintype.card I).choose p * (2*((294/1000)*exp (-d))) := by
  have ha := h.fee p (abs_of_pos h.slope)
  have hb := h.fee p ((abs_neg t).trans (abs_of_pos h.slope))
  unfold mass charge
  rw [sum_add_distrib]
  exact (add_le_add ha hb).trans_eq (by ring)

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Bound.charge_sum
