import ExtraLowerRadial
import LargeLowerReceipt

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Band
variable {X Y d A U V t R e F κ : ℝ} {m k n : ℕ} {K : Kernel h w X Y d}
open Cert
variable {a b : Grid} {Q : ℕ}


namespace Seal

def flip (h : ℕ) (b : Grid) : Grid := fun y x => b ((h+1-y)%h) x

def side (h w m k : ℕ) (a b : Grid) : Grid := fun y x =>
  acc (fun j => a ((y+j)%h) x + a ((y+j)%h) ((x+k)%w)) m +
  acc (fun j => flip h b y ((x+j)%w) + flip h b ((y+m)%h) ((x+j)%w)) k

theorem slide {l : ℕ} [NeZero l] (y : Fin l) (j : ℕ) :
    (y+j).val = (y.val+j)%l := by
  rw [← Fin.val_natCast,Nat.cast_add,Fin.cast_val_eq_self]

set_option maxHeartbeats 600000 in
theorem equal (ha : K.H.weight = Cert.value Q a) (hb : K.V.weight = Cert.value Q b)
    (hQ : 0 < Q) (hn : 0 < m+k) :
    face K.H.weight K.V.weight m k =
      Cert.value (2*Q*(m+k)) (side h w m k a b) := by
  have hv (y : Fin h) (x : Fin w) :
      -K.V.weight (y,x) = Cert.value Q (flip h b) (y,x) := by
    rw [← K.oddV,hb]
    simp only [Cert.value,flip_val,flip]
  funext ⟨y,x⟩
  rw [face_sum]
  simp only [ha,hv,Cert.value,slide,side,acc_nat,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat,← add_div,← sum_div,sum_sub_distrib,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul]
  have hh : (0:ℝ) < (m+k:ℕ) := Nat.cast_pos.mpr hn
  push_cast at hh
  field_simp
  ring

theorem quote_exp {x : ℝ}
    (ht : 0 < t) (hk : 0 ≤ κ) {q : ℝ} (hq : exp (-x) ≤ q)
    (hf : (if m=0 ∨ k=0 then (2:ℝ) else 4)*((1/t)*(Cup.factor κ)*q) ≤ F) :
    Bill.quote m k t x κ ≤ F := by
  unfold Bill.quote
  refine le_trans ?_ hf
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by unfold Cup.factor; positivity)) (by split <;> norm_num)

def partialExp (e : ℝ) := ∑ i ∈ range 10, (e/16)^i/(i.factorial:ℝ)

theorem exp_upper {e q : ℝ} (he : 0 ≤ e)
    (h : 0 < partialExp e) (hq : 1/(partialExp e)^16 ≤ q) : exp (-e) ≤ q := by
  have h1 : partialExp e ≤ exp (e/16) := sum_le_exp_of_nonneg (by positivity) _
  have h2 : exp e = exp (e/16)^16 := by
    calc
      _ = exp ((16:ℕ)*(e/16)) := by norm_num; ring
      _ = _ := exp_nat_mul _ _
  rw [exp_neg,h2]
  refine le_trans ?_ hq
  rw [one_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ h.le h1 _)

omit [NeZero h] [NeZero w] in
theorem focus {Q S B J D : ℕ} {g : Grid} {r : ℝ}
    (hQ : 0 < Q) (hS : 0 < S) (hD : 0 < D)
    (hv : Slow.amount h w Q S J D g = B)
    (hB : (B/S:ℝ) ≤ 30)
    (hR : (B/S:ℝ)/(999/1000)+1/10000 ≤ (J/D:ℝ)*R-e-r)
    (hr : exp (-r) ≤ κ) :
    Cup.Focus (I:=Label h w) (Cert.value Q g) (J/D:ℝ) R e κ := by
  have ht := Slow.amount_le (h:=h) (w:=w) g hQ hS hD J
  rw [hv] at ht
  exact ⟨ht.trans hB,r,(add_le_add_right (div_le_div_of_nonneg_right ht
    (by norm_num : (0:ℝ) ≤ 999/1000)) _).trans hR,hr⟩

theorem line (ha : K.H.weight = Cert.value Q a) (hb : K.V.weight = Cert.value Q b)
    (hs : Mirror K.H.weight K.V.weight)
    (hQ : 0 < Q) (hn : 0 < m+k)
    (C : Receipt h w (2*Q*(m+k)) (side h w m k a b) R e)
    (ht : (C.U/C.D:ℝ) = t)
    (hr : (m+k:ℕ)*(R-1/t) ≤ billRate m k A U V)
    (hc : Cup.Focus (I:=Label h w) (Cert.value (2*Q*(m+k)) (side h w m k a b)) t R e κ)
    (hf : Bill.quote m k t e κ ≤ F) :
    Bill.Line K A U V m k F := by
  have he := equal ha hb hQ hn
  have skew : ∃ σ : Label h w → Label h w, Function.Involutive σ ∧
      ∀ i, Cert.value (2*Q*(m+k)) (side h w m k a b) (σ i) =
        -Cert.value (2*Q*(m+k)) (side h w m k a b) i := by
    rw [← he]
    exact ⟨_,offset_twice m k,fun i => by rw [face,face,hs.skew,neg_div]⟩
  apply Bill.line (κ:=κ) hs _ (by rw [he]; exact hc) hn hr hf
  rw [he,← ht]
  exact (C.pack (by positivity) skew).ok

end Seal

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Seal.equal
#print axioms Kasumi.Grid.Extra.Seal.exp_upper
#print axioms Kasumi.Grid.Extra.Seal.line
