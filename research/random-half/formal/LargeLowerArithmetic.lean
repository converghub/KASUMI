import LargeLowerChecks
import LargeLowerTorus

/-! Integer certificates for the two-dimensional price sums. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Cert
abbrev Grid := ℕ → ℕ → ℕ
variable {h w P Q S U D : ℕ}

def count (h w : ℕ) (g : Grid) := acc (fun y => acc (g y) w) h

theorem count_sum (g : Grid) : (count h w g:ℝ) =
    ∑ i : Label h w, (g i.1.val i.2.val:ℝ) := by
  have hr (y : ℕ) : acc (g y) w = ∑ x : Fin w, g y x.val := by
    rw [acc_nat,Fin.sum_univ_eq_sum_range (g y)]
  rw [count,Fintype.sum_prod_type,acc_nat,← Fin.sum_univ_eq_sum_range]
  simp only [hr,Nat.cast_sum]

def cost (S U D : ℕ) := (30*U^2*D^2+3*U^4)*S/(60*D^4+16*U^2*D^2)+1

theorem cost_le (hS : 0 < S) (hD : 0 < D) (U : ℕ) :
    Tilt.price ((U:ℝ)/D) ≤ (cost S U D:ℝ)/S := by
  have hx : Tilt.price ((U:ℝ)/D) =
      (30*(U:ℝ)^2*D^2+3*U^4)/(60*(D:ℝ)^4+16*U^2*D^2) := by
    unfold Tilt.price
    have hd : (0:ℝ) < D := Nat.cast_pos.mpr hD
    field_simp
    ring
  have hd : 0 < 60*D^4+16*U^2*D^2 := by positivity
  rw [hx,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (cost S U D:ℝ)]
  exact_mod_cast (Nat.lt_mul_div_succ ((30*U^2*D^2+3*U^4)*S) hd).le

def value (Q : ℕ) (g : Grid) (i : Label h w) := ((g i.1.val i.2.val:ℝ)-Q)/Q

def clipped (a M N : ℕ) :=
  if a=0 then 4*M
  else if a=1 then (if 4*M ≤ N then 2*M else if 8*M ≤ 3*N then 3*M else 4*M)
  else if 80*M ≤ Phase.radius a*N then 0 else 4*M

def totalCost (h w Q S U D : ℕ) (g : Grid) (a : ℕ) :=
  count h w (fun y x => cost S (clipped a (U*delta (g y x) Q) (D*Q)) (4*(D*Q)))

theorem value_abs (g : Grid) (i : Label h w) :
    |value Q g i| = (delta (g i.1.val i.2.val) Q:ℝ)/Q := by
  rw [value,abs_div,Nat.abs_cast,delta_cast]

theorem clipped_eq (a M N : ℕ) (hN : 0 < N) :
    Phase.trim a (2*M/N)/2 = (clipped a M N:ℝ)/(4*N) := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (2:ℝ)*M/N ≤ 1/2 ↔ 4*M ≤ N := by
    rw [div_le_div_iff₀ hn (by norm_num),mul_right_comm,one_mul]
    rw [show (2:ℝ)*2*M = 4*M by ring]
    exact_mod_cast Iff.rfl
  have h2 : (2:ℝ)*M/N ≤ 3/4 ↔ 8*M ≤ 3*N := by
    rw [div_le_div_iff₀ hn (by norm_num),mul_right_comm]
    rw [show (2:ℝ)*4*M = 8*M by ring]
    exact_mod_cast Iff.rfl
  have h3 : (40:ℝ)*(2*M/N) ≤ Phase.radius a ↔ 80*M ≤ Phase.radius a*N := by
    rw [← mul_div_assoc,div_le_iff₀ hn,show (40:ℝ)*(2*M)=80*M by ring]
    exact_mod_cast Iff.rfl
  unfold Phase.trim clipped
  simp only [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*M/N),h1,h2,h3]
  split_ifs <;> push_cast <;> ring

theorem totalCost_le (g : Grid) (hQ : 0 < Q) (hS : 0 < S) (hD : 0 < D) (U a : ℕ) :
    Phase.effort (fun i : Label h w => 2*((U:ℝ)/D)*value Q g i) a ≤
      (totalCost h w Q S U D g a:ℝ)/S := by
  rw [totalCost,count_sum,sum_div]
  apply sum_le_sum
  intro i _
  dsimp only
  refine le_trans ?_ (cost_le hS (Nat.mul_pos (show 0<4 by decide) (Nat.mul_pos hD hQ))
    (clipped a (U*delta (g i.1.val i.2.val) Q) (D*Q)))
  rw [Nat.cast_mul 4,Nat.cast_ofNat,← clipped_eq a _ _ (Nat.mul_pos hD hQ),
    Nat.cast_mul,Nat.cast_mul,← mul_assoc,← div_mul_div_comm,← value_abs]
  rw [mul_div_assoc]
  rcases le_total 0 (value Q g i) with hz|hz
  · rw [abs_of_nonneg hz]
  rw [abs_of_nonpos hz,mul_neg,Phase.trim_neg,neg_div,Tilt.price_neg]

end Cert

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Cert.totalCost_le
