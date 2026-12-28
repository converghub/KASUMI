import DeepFloorTransit
import ExtraLowerPrice

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Track Band
variable {X Y d A U V t R e F κ B z : ℝ} {m k n : ℕ} {K : Kernel h w X Y d}
namespace Gale


def wind (s : Bool) (z : ℝ) := if s then z else -z

theorem straight (a b : Dir) (m k : ℕ) :
    net dy (elbow a b m k) = (m:ℤ)*dy a+(k:ℤ)*dy b := by
  induction m with
  | zero =>
    simp only [elbow,List.replicate_zero,List.nil_append,Nat.cast_zero,zero_mul,zero_add]
    induction k with
    | zero => simp [net]
    | succ k ih => rw [List.replicate_succ,net,ih]; push_cast; ring
  | succ m ih =>
    unfold elbow at ih ⊢
    rw [List.replicate_succ,List.cons_append,net,ih]
    push_cast
    ring

theorem heading (H V : Label h w → ℝ) (p : Label h w) (s r : Bool)
    (m k : ℕ) (z : ℝ) :
    chord (bias H z) V p (vert s) (horz r) m k =
    chord H V p (vert s) (horz r) m k + m*wind s z := by
  rw [chord,chord,pay,pay,straight,straight]
  cases s <;> cases r <;> simp only [vert,horz,dy,wind] <;>
    norm_num <;> ring

def fee (K : Kernel h w X Y d) (A U V B z : ℝ) (m k : ℕ)
    (S : Finset (Label h w)) (p : Label h w) (s r : Bool) :=
  Bill.fee K A (U+(B-wind s z)) V m k S p s r

def tab (K : Kernel h w X Y d) (A U V B z : ℝ) (m k : ℕ)
    (S : Finset (Label h w)) (p : Label h w) :=
  let f := fee K A U V B z m k S p
  f true true + f false false + if m=0 ∨ k=0 then 0 else f true false + f false true

theorem fee_pos (S : Finset (Label h w)) (p : Label h w) (s r : Bool) :
    0 ≤ fee K A U V B z m k S p s r := Bill.fee_pos ..

theorem fee_le (S : Finset (Label h w)) (p : Label h w) (s r : Bool) :
    fee K A U V B z m k S p s r ≤ tab K A U V B z m k S p := by
  have h₁ := fee_pos (K:=K) (A:=A) (U:=U) (V:=V) (m:=m) (k:=k) (B:=B) (z:=z) S p true true
  have h₂ := fee_pos (K:=K) (A:=A) (U:=U) (V:=V) (m:=m) (k:=k) (B:=B) (z:=z) S p false false
  by_cases hm : m=0
  · subst m
    have hh (s r : Bool) : fee K A U V B z 0 k S p s r = fee K A U V B z 0 k S p r r := by
      simp [fee,Bill.fee,chord,elbow,billRate]
    rw [hh]
    cases r <;> simp only [tab,true_or,if_true,add_zero] <;> linarith only [h₁,h₂]
  by_cases hk : k=0
  · subst k
    have hh (s r : Bool) : fee K A U V B z m 0 S p s r = fee K A U V B z m 0 S p s s := by
      simp [fee,Bill.fee,chord,elbow]
    rw [hh]
    cases s <;> simp only [tab,or_true,if_true,add_zero] <;> linarith only [h₁,h₂]
  have h₃ := fee_pos (K:=K) (A:=A) (U:=U) (V:=V) (m:=m) (k:=k) (B:=B) (z:=z) S p true false
  have h₄ := fee_pos (K:=K) (A:=A) (U:=U) (V:=V) (m:=m) (k:=k) (B:=B) (z:=z) S p false true
  cases s <;> cases r <;> simp only [tab,if_neg (not_or.mpr ⟨hm,hk⟩)] <;>
    linarith only [h₁,h₂,h₃,h₄]

def charge (K : Kernel h w X Y d) (A U V B z : ℝ) (n : ℕ)
    (S : Finset (Label h w)) (p : Label h w) :=
  ∑ i ∈ range (n+1), tab K A U V B z i (n-i) S p

theorem tab_pos (S : Finset (Label h w)) (p : Label h w) :
    0 ≤ tab K A U V B z m k S p := (fee_pos S p true true).trans (fee_le S p true true)

theorem positive (S : Finset (Label h w)) (p : Label h w) :
    0 ≤ charge K A U V B z n S p := sum_nonneg (fun _ _ => tab_pos ..)

theorem covers (S : Finset (Label h w)) (hn : 0 < n) :
    Covers (bias (K.H.atEdge S) z) (K.V.atEdge S) n A (U+B) V
      (charge K A U V B z n S) := by
  intro p s r m k he
  have ht : tab K A U V B z m k S p ≤ charge K A U V B z n S p := by
    have hu := single_le_sum (f:=fun i => tab K A U V B z i (n-i) S p)
      (fun _ _ => tab_pos ..) (mem_range.mpr (show m < n+1 by omega))
    dsimp only at hu
    rwa [show n-m = k by omega] at hu
  have hh := (fee_le S p s r).trans ht
  have hv := (le_max_right _ _).trans hh
  rw [he,div_le_iff₀ (Nat.cast_pos.mpr hn)] at hv
  rw [heading]
  unfold billRate at *
  linarith only [hv]

end Gale

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.Gale.heading
#print axioms Kasumi.Grid.Deep.Tide.Gale.covers
