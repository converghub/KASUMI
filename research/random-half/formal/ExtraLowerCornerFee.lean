import ExtraLowerSignal

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Band
variable {X Y d A U V t R e F κ : ℝ} {m k n : ℕ} {K : Kernel h w X Y d}


namespace Bill

def fee (K : Kernel h w X Y d) (A U V : ℝ) (m k : ℕ)
    (S : Finset (Label h w)) (p : Label h w) (s r : Bool) :=
  max 0 ((chord (K.H.atEdge S) (K.V.atEdge S) p (vert s) (horz r) m k -
    billRate m k A U V) / (m+k:ℕ))

def tab (K : Kernel h w X Y d) (A U V : ℝ) (m k : ℕ)
    (S : Finset (Label h w)) (p : Label h w) :=
  let f := fee K A U V m k S p
  f true true + f false false + if m=0 ∨ k=0 then 0 else f true false + f false true

theorem fee_pos (S : Finset (Label h w)) (p : Label h w) (s r : Bool) :
    0 ≤ fee K A U V m k S p s r := le_max_left _ _

theorem fee_le (S : Finset (Label h w)) (p : Label h w) (s r : Bool) :
    fee K A U V m k S p s r ≤ tab K A U V m k S p := by
  have h₁ := fee_pos (K:=K) (A:=A) (U:=U) (V:=V) (m:=m) (k:=k) S p true true
  have h₂ := fee_pos (K:=K) (A:=A) (U:=U) (V:=V) (m:=m) (k:=k) S p false false
  by_cases hm : m=0
  · subst m
    have hh (s r : Bool) : fee K A U V 0 k S p s r = fee K A U V 0 k S p r r := by
      simp [fee,chord,elbow]
    rw [hh]
    cases r <;> simp only [tab,true_or,if_true,add_zero] <;> linarith only [h₁,h₂]
  by_cases hk : k=0
  · subst k
    have hh (s r : Bool) : fee K A U V m 0 S p s r = fee K A U V m 0 S p s s := by
      simp [fee,chord,elbow]
    rw [hh]
    cases s <;> simp only [tab,or_true,if_true,add_zero] <;> linarith only [h₁,h₂]
  have h₃ := fee_pos (K:=K) (A:=A) (U:=U) (V:=V) (m:=m) (k:=k) S p true false
  have h₄ := fee_pos (K:=K) (A:=A) (U:=U) (V:=V) (m:=m) (k:=k) S p false true
  cases s <;> cases r <;> simp only [tab,if_neg (not_or.mpr ⟨hm,hk⟩)] <;>
    linarith only [h₁,h₂,h₃,h₄]

theorem tab_pos (S : Finset (Label h w)) (p : Label h w) :
    0 ≤ tab K A U V m k S p := (fee_pos S p true true).trans (fee_le S p true true)

theorem tip_sum {I : Type} [DecidableEq I] [Fintype I] {W : I → ℝ}
    (hb : Bound W t R e) (hc : Cup.Focus W t R e κ) {v : ℝ} (hv : |v| = 1) (q : ℕ) :
    mass univ q (fun S => tip R (1/t) (v*signal W S)) ≤
      (Fintype.card I).choose q * ((1/t)*(Cup.factor κ)*exp (-e)) := by
  have hu : |t*v| = t := by rw [abs_mul,hv,abs_of_pos hb.slope,mul_one]
  have ht := Cup.fee hb hc q hu
  unfold mass at ht ⊢
  simp only [Cup.scaled hb.slope,← mul_assoc t,← mul_sum]
  refine (mul_le_mul_of_nonneg_left ht (one_div_pos.mpr hb.slope).le).trans_eq ?_
  ring

theorem fee_sum (hs : Mirror K.H.weight K.V.weight)
    (hb : Bound (face K.H.weight K.V.weight m k) t R e)
    (hc : Cup.Focus (face K.H.weight K.V.weight m k) t R e κ)
    (hn : 0 < m+k) (hr : (m+k:ℕ)*(R-1/t) ≤ billRate m k A U V)
    (q : ℕ) (p : Label h w) (s r : Bool) :
    mass univ q (fun S => fee K A U V m k S p s r) ≤
      (Fintype.card (Label h w)).choose q * ((1/t)*(Cup.factor κ)*exp (-e)) := by
  have hv : |tone s r| = 1 := by unfold tone; split <;> simp
  refine le_trans ?_ (tip_sum (hb.perm (order s r p)) (hc.perm (order s r p)) hv q)
  apply sum_le_sum
  intro S _
  unfold fee tip
  rw [face_signal K S hs p s r m k hn]
  apply max_le_max_left
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
  linarith only [hr]

end Bill

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Bill.fee_sum
#print axioms Kasumi.Grid.Extra.Bill.fee_le
