import Multiscale
import SmallHalf
import HalfSample
import Miss
import Mathlib.Data.Nat.Log

/-! Two budgets on exactly the same grid. An explicit logarithmic saving
holds even with a linear functional for every seed. -/
noncomputable section
namespace Kasumi.Grid
open Finset Smooth OrderLaw.Oracle
variable {m k : ℕ}

abbrev square (m : ℕ) := unitGrid (2*m) (2*m)
abbrev region (m : ℕ) := slab (2*m) (2*m) m

theorem linear_full (m : ℕ) :
    LinearCan (square m) (region m) (m*m) m := by
  by_cases hm : 3 ≤ m
  · exact half_sample hm
  have cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · refine ⟨Unit,inferInstance,fun _ => 1,fun _ _ => 0,by simp,by simp,
      fun _ => show Reads 0 _ from fun _ _ => rfl,fun _ => LinearRule.zero _,?_⟩
    intro r _
    simp [loss,region,total,slab]
  · norm_num
    apply grid_sample (m := 1) (k := 1) (by decide) (by decide) 1 1
    intro p hl hu
    have : p = 1 ∨ p = 2 := by omega
    rcases this with rfl|rfl <;> norm_num [Band.hyper,sum_range_succ,Nat.choose]
  · norm_num
    exact four_upper.mono (by decide) le_rfl

open Classical in
def K (m : ℕ) := Nat.find (show ∃ k, RandomCan (square m) (region m) k m from
  ⟨_,(linear_full m).random⟩)

open Classical in
def Kₗ (m : ℕ) := Nat.find (show ∃ k, LinearCan (square m) (region m) k m from
  ⟨_,linear_full m⟩)

theorem minimum (m : ℕ) :
    IsLeast {k | RandomCan (square m) (region m) k m} (K m) := by
  classical
  unfold K
  exact ⟨Nat.find_spec _,fun _ h => Nat.find_min' _ h⟩

theorem linear_minimum (m : ℕ) :
    IsLeast {k | LinearCan (square m) (region m) k m} (Kₗ m) := by
  classical
  unfold Kₗ
  exact ⟨Nat.find_spec _,fun _ h => Nat.find_min' _ h⟩

theorem threshold :
    RandomCan (square m) (region m) k m ↔ K m ≤ k :=
  ⟨fun h => (minimum m).2 h,fun h => RandomCan.mono (minimum m).1 h le_rfl⟩

theorem linear_threshold :
    LinearCan (square m) (region m) k m ↔ Kₗ m ≤ k :=
  ⟨fun h => (linear_minimum m).2 h,fun h => LinearCan.mono (linear_minimum m).1 h le_rfl⟩

theorem K_le_linear (m : ℕ) : K m ≤ Kₗ m :=
  threshold.mp ((linear_threshold (m := m)).mpr le_rfl).random

theorem budgets (m : ℕ) : m ≤ 2*K m ∧ K m ≤ Kₗ m ∧ Kₗ m ≤ m*m := by
  refine ⟨?_,K_le_linear m,linear_threshold.mp (linear_full m)⟩
  by_cases h : 0 < m
  · exact miss_half h (threshold.mpr le_rfl)
  omega

theorem values : K 1 = 1 ∧ K 2 = 3 ∧ Kₗ 1 = 1 ∧ Kₗ 2 = 3 := by
  have h1 := minimum 1
  have h2 := minimum 2
  have h3 := (linear_threshold (m := 2) (k := 3)).mp (by norm_num; exact four_upper)
  simp only [Nat.cast_one,Nat.cast_ofNat] at h1 h2
  have e1 := h1.unique two_exact
  have e2 := h2.unique four_exact
  exact ⟨e1,e2,by have := budgets 1; omega,by have := budgets 2; omega⟩

private theorem scale_aux (u : ℕ) (hu : 8 ≤ u) :
    38 ≤ 2^u ∧ 64*(u+1) ≤ 2^(2*u) := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ (2:ℕ) u,Nat.mul_succ 2 u,pow_add]
    omega

private theorem mul_cost {d : ℕ} (hd : 0 < d) (hm : 0 < m) (hw : 38*2^d ≤ m)
    (hs : 4*d*2^(2*d) ≤ m^2) : d * Kₗ m ≤ 121 * m^2 := by
  let a := 120*m^2/d^2+1
  obtain ⟨ha,hb⟩ := copy_cost (120*m^2) (show 0 < d^2 by positivity)
  change 120*m^2 ≤ a * d^2 at ha
  change a * d^2 ≤ 120*m^2 + d^2 at hb
  have hk := linear_threshold.mp (levels_120 hm hd hw ((ha.trans_eq (Nat.mul_comm a _))))
  have ht := Nat.mul_le_mul_left d hk
  have hlo : d ≤ 2^(2*d) := by
    have : 2*d < 2^(2*d) := Nat.lt_two_pow_self
    omega
  have hcost : d + (∑ j ∈ range d, cost j) ≤ 4*2^(2*d) := by
    have := cost_sum d
    omega
  linarith only [ht,hb,Nat.mul_le_mul_left d hcost,hs]

/-- Base-two logarithm with one added, valid even for m=1. -/
def depth (m : ℕ) := Nat.log 2 m + 1

theorem upper_rate (m : ℕ) : depth m * Kₗ m ≤ 132*m^2 := by
  let L := depth m
  by_cases h : L ≤ 132
  · exact (Nat.mul_le_mul h (budgets m).2.2).trans_eq (by rw [sq])
  have hm : 0 < m := by
    by_contra! he
    have : m = 0 := by omega
    simp [L,depth,this] at h
  let u := L/16
  let d := L - 1 - u
  have h1 : 8 ≤ u := by dsimp [u]; omega
  have h2 : d + u = Nat.log 2 m := by dsimp [d,u,L,depth] at *; omega
  have h3 : 121 * L ≤ 132 * d := by dsimp [d,u]; omega
  have hd : 0 < d := by omega
  obtain ⟨h38,hu⟩ := scale_aux _ h1
  have hp : 2^u*2^d ≤ m := by
    rw [← pow_add,add_comm u d,h2]; exact Nat.pow_log_le_self 2 hm.ne'
  have hw : 38*2^d ≤ m := (Nat.mul_le_mul_right _ h38).trans hp
  have hs : 4*d*2^(2*d) ≤ m^2 := by
    refine le_trans ?_ (Nat.pow_le_pow_left hp 2)
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm u 2,mul_comm d 2]
    apply Nat.mul_le_mul_right
    have : 4*d ≤ 64*(u+1) := by dsimp [d,u]; omega
    exact this.trans hu
  have ht := mul_cost hd hm hw hs
  have hb := Nat.mul_le_mul_right (Kₗ m) h3
  change L * Kₗ m ≤ _
  linarith only [ht,hb]

theorem unrestricted_upper (m : ℕ) : depth m * K m ≤ 132*m^2 :=
  (Nat.mul_le_mul_left _ (K_le_linear m)).trans (upper_rate m)

theorem saving (factor : ℕ) :
    ∀ m : ℕ, 2^(132*factor) ≤ m → factor * K m ≤ m^2 := by
  intro m hm
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hm
  have he : 132*factor ≤ depth m := by unfold depth; omega
  linarith only [Nat.mul_le_mul_right (K m) he,unrestricted_upper m]

end Kasumi.Grid
#print axioms Kasumi.Grid.minimum
#print axioms Kasumi.Grid.values
#print axioms Kasumi.Grid.upper_rate
#print axioms Kasumi.Grid.saving
