import ExtraLowerCornerFee

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Band
variable {X Y d A U V t R e F κ : ℝ} {m k n : ℕ} {K : Kernel h w X Y d}
variable {u : ℕ → ℝ}

namespace Bill

def charge (K : Kernel h w X Y d) (A U V : ℝ) (n : ℕ)
    (S : Finset (Label h w)) (p : Label h w) :=
  ∑ i ∈ range (n+1), tab K A U V i (n-i) S p

theorem positive (S : Finset (Label h w)) (p : Label h w) :
    0 ≤ charge K A U V n S p := sum_nonneg (fun _ _ => tab_pos ..)

theorem covers (S : Finset (Label h w)) (hn : 0 < n) :
    Covers (K.H.atEdge S) (K.V.atEdge S) n A U V (charge K A U V n S) := by
  intro p s r m k he
  have ht : tab K A U V m k S p ≤ charge K A U V n S p := by
    have hu := single_le_sum (f:=fun i => tab K A U V i (n-i) S p)
      (fun _ _ => tab_pos ..) (mem_range.mpr (show m < n+1 by omega))
    dsimp only at hu
    rwa [show n-m = k by omega] at hu
  have hh := (fee_le S p s r).trans ht
  have hv := (le_max_right _ _).trans hh
  rw [he,div_le_iff₀ (Nat.cast_pos.mpr hn)] at hv
  linarith only [hv]

def Line (K : Kernel h w X Y d) (A U V : ℝ) (m k : ℕ) (F : ℝ) :=
  ∀ (q : ℕ) (p : Label h w),
    mass univ q (fun S => tab K A U V m k S p) ≤
      (Fintype.card (Label h w)).choose q * F

def quote (m k : ℕ) (t e κ : ℝ) :=
  (if m=0 ∨ k=0 then (2:ℝ) else 4)*((1/t)*(Cup.factor κ)*exp (-e))

theorem line (hs : Mirror K.H.weight K.V.weight)
    (hb : Bound (face K.H.weight K.V.weight m k) t R e)
    (hc : Cup.Focus (face K.H.weight K.V.weight m k) t R e κ)
    (hn : 0 < m+k) (hr : (m+k:ℕ)*(R-1/t) ≤ billRate m k A U V)
    (hf : quote m k t e κ ≤ F) :
    Line K A U V m k F := by
  intro q p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
  have ht := fee_sum hs hb hc hn hr q p
  unfold mass at ht ⊢
  by_cases hk : m=0 ∨ k=0
  · simp only [tab,quote,if_pos hk,add_zero,sum_add_distrib]
    linarith only [ht true true,ht false false]
  simp only [tab,quote,if_neg hk,sum_add_distrib]
  linarith only [ht true true,ht false false,ht true false,ht false true]

def Table (K : Kernel h w X Y d) (A U V : ℝ) (n : ℕ) (F : ℝ) :=
  ∀ q, mass univ q (fun S => ∑ p, charge K A U V n S p) ≤
    (Fintype.card (Label h w)).choose q * F

theorem table (hs : ∀ i ≤ n, Line K A U V i (n-i) (u i))
    (hf : (h:ℝ)*w*(∑ i ∈ range (n+1), u i) ≤ F) :
    Table K A U V n F := by
  intro q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
  let M := ((Fintype.card (Label h w)).choose q:ℝ)
  have ht (p : Label h w) :
      mass univ q (fun S => charge K A U V n S p) ≤ M*(∑ i ∈ range (n+1), u i) := by
    unfold mass charge
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun i hi => hs i (Nat.le_of_lt_succ (mem_range.mp hi)) q p
  unfold mass
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) (fun p _ => ht p)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul]
  simp only [M,Fintype.card_prod,Fintype.card_fin]
  ring

end Bill

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Bill.line
#print axioms Kasumi.Grid.Extra.Bill.table
