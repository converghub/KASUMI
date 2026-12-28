import LinearRule
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-! Uniform finite experiments with a hard read budget.
Variance composes under an independent product for each fixed input.
The bounds may depend on that input. -/
noncomputable section
namespace Kasumi
open Finset OrderLaw.Oracle
variable {V E : Type} [DecidableEq V] [Fintype E]

def Unbiased (G : Net V E) (k : ℕ) (F B : (V → ℝ) → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (a : Ω → (V → ℝ) → ℝ),
    (∀ j, Reads k (a j)) ∧ (∀ j, LinearRule (a j)) ∧ ∀ r, Input G r →
      (∑ j, (a j r - F r)) = 0 ∧
      (∑ j, (a j r - F r)^2) ≤ (Fintype.card Ω:ℝ) * B r

namespace Unbiased
variable {G : Net V E} {k l : ℕ} {F H B D : (V → ℝ) → ℝ}

theorem relax (h : Unbiased G k F B) (hl : k ≤ l) (hd : ∀ r, Input G r → B r ≤ D r) :
    Unbiased G l F D := by
  obtain ⟨Ω,io,no,a,ha,hlA,he⟩ := h
  exact ⟨Ω,io,no,a,fun j => (ha j).weaken hl,hlA,fun r hr =>
    ⟨(he r hr).1,(he r hr).2.trans (mul_le_mul_of_nonneg_left (hd r hr) (Nat.cast_nonneg _))⟩⟩

theorem zero (G : Net V E) : Unbiased G 0 (fun _ => 0) (fun _ => 0) := by
  exact ⟨Unit,inferInstance,inferInstance,fun _ _ => 0,fun _ =>
    show Reads 0 (fun _ => (0:ℝ)) from fun _ _ => rfl,fun _ => LinearRule.zero V,fun _ _ => by simp⟩

theorem add (h : Unbiased G k F B) (h' : Unbiased G l H D) :
    Unbiased G (k+l) (fun r => F r + H r) (fun r => B r + D r) := by
  obtain ⟨Ω,io,no,a,ha,hlA,he⟩ := h
  obtain ⟨Ξ,ix,nx,b,hb,hlB,hu⟩ := h'
  refine ⟨Ω × Ξ,inferInstance,inferInstance,fun j r => a j.1 r + b j.2 r,
    fun j => (ha j.1).bind (f := fun x r => x + b j.2 r)
      (fun x => (hb j.2).map (x + ·)),fun j => (hlA j.1).add (hlB j.2),?_⟩
  intro r hr
  obtain ⟨az,ab⟩ := he r hr
  obtain ⟨bz,bb⟩ := hu r hr
  have hw (i : Ω) (j : Ξ) : a i r + b j r - (F r + H r) =
      (a i r - F r) + (b j r - H r) := by ring
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [hw]
  constructor
  · rw [show (∑ i, ∑ j, (a i r - F r + (b j r - H r))) =
        (Fintype.card Ξ : ℝ) * (∑ i, (a i r - F r)) by
        simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,bz,add_zero,← mul_sum],
      az,mul_zero]
  · simp only [add_sq,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← mul_sum,bz,mul_zero,sum_const_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left ab (Nat.cast_nonneg (α := ℝ) (Fintype.card Ξ)),
      mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))]

theorem scale (h : Unbiased G k F B) (c : ℝ) :
    Unbiased G k (fun r => c * F r) (fun r => c^2 * B r) := by
  obtain ⟨Ω,io,no,a,ha,hlA,he⟩ := h
  refine ⟨Ω,io,no,fun j r => c * a j r,fun j => (ha j).map (c * ·),fun j => (hlA j).mul c,?_⟩
  intro r hr
  obtain ⟨hz,hb⟩ := he r hr
  simp only [← mul_sub,mul_pow,← mul_sum,hz,mul_zero,true_and]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg c)).trans_eq (by ring)

theorem sum {J : Type} (s : Finset J) (c : J → ℕ) (f b : J → (V → ℝ) → ℝ)
    (hs : ∀ j ∈ s, Unbiased G (c j) (f j) (b j)) :
    Unbiased G (∑ j ∈ s, c j) (fun r => ∑ j ∈ s, f j r) (fun r => ∑ j ∈ s, b j r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero G
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (hs j (mem_insert_self ..)).add (ih fun i hi => hs i (mem_insert_of_mem hi))

theorem replicate (h : Unbiased G k F B) {n : ℕ} (hn : 0 < n) :
    Unbiased G (n*k) F (fun r => B r / n) := by
  have t := sum (range n) (fun _ => k) (fun _ => F) (fun _ => B) (fun _ _ => h)
  simp only [sum_const,card_range,smul_eq_mul,nsmul_eq_mul] at t
  have ht := t.scale (n:ℝ)⁻¹
  have hn' : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hw (r) : ((n:ℝ)⁻¹)^2 * ((n:ℝ)*B r) = B r / n := by field_simp; ring
  simpa only [inv_mul_cancel_left₀ hn',hw] using ht

theorem draw {I : Type} [Fintype I] [Nonempty I] (f : I → (V → ℝ) → ℝ)
    (ha : ∀ i, Reads k (f i)) (hl : ∀ i, LinearRule (f i)) (ht : ∀ r, (∑ i, f i r) = F r) :
    Unbiased G k F (fun r => Fintype.card I * (∑ i, (f i r)^2) - (F r)^2) := by
  let N := (Fintype.card I:ℝ)
  refine ⟨I,inferInstance,inferInstance,fun i r => N * f i r,fun i => (ha i).map (N * ·),fun i => (hl i).mul N,?_⟩
  intro r _
  constructor
  · rw [sum_sub_distrib,← mul_sum,ht,sum_const,card_univ,nsmul_eq_mul,sub_self]
  · simp only [sub_sq,mul_pow,sum_sub_distrib,sum_add_distrib,sum_const,
      card_univ,nsmul_eq_mul,← sum_mul,← mul_sum,ht]
    unfold N
    exact le_of_eq (by ring)

theorem absolute {A : Finset V} {d : ℝ} (hd : 0 < d)
    (h : Unbiased G k F B)
    (hD : ∀ r, Input G r → (total A r - F r)^2 + B r ≤ d^2) :
    LinearCan G A k d := by
  obtain ⟨Ω,io,no,a,ha,hlA,he⟩ := h
  have hn : 0 < (Fintype.card Ω:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨Ω,io,fun _ => (Fintype.card Ω:ℝ)⁻¹,a,fun _ => inv_nonneg.mpr hn.le,
    ?_,ha,hlA,?_⟩
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']
  intro r hr
  obtain ⟨hz,hb⟩ := he r hr
  have hs := mul_le_mul_of_nonneg_left (hD r hr) hn.le
  have key : (∑ j, 2*d*loss A (a j) r) ≤
      ∑ j, (d^2 + (total A r - F r)^2 + (a j r-F r)^2 -
        2 * (total A r - F r) * (a j r-F r)) := by
    refine sum_le_sum fun j _ => ?_
    have t := sq_nonneg (d - |total A r - a j r|)
    rw [sub_sq,sq_abs] at t
    unfold loss
    linarith only [t]
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum,hz,mul_zero,sub_zero] at key
  rw [← mul_sum,inv_mul_le_iff₀ hn]
  apply le_of_mul_le_mul_left _ hd
  linarith only [key,hs,hb]

end Unbiased
end Kasumi
#print axioms Kasumi.Unbiased.absolute
#print axioms Kasumi.Unbiased.replicate
