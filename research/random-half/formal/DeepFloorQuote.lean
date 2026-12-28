import DeepFloorToll
import ExtraLowerElbows

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Track Band
variable {X Y d A U V t R e F κ B z : ℝ} {m k n : ℕ} {K : Kernel h w X Y d}
namespace Gale


def Line (K : Kernel h w X Y d) (A U V B : ℝ) (m k : ℕ) (F : ℝ) :=
  ∀ z, |z| ≤ B → ∀ (q : ℕ) (p : Label h w),
    mass univ q (fun S => tab K A U V B z m k S p) ≤
      (Fintype.card (Label h w)).choose q * F

def quote (m k : ℕ) (B t e κ : ℝ) :=
  (if m=0 ∨ k=0 then (1:ℝ) else 2)*unit m k B t e κ

theorem quote_exp {v w : ℝ} (ht : 0 < t) (hk : 0 ≤ κ)
    (hv : exp (-e) ≤ v) (hw : exp (-(t*m/(m+k:ℕ)*(2*B))) ≤ w)
    (hf : (if m=0 ∨ k=0 then (1:ℝ) else 2)*((1/t)*Cup.factor κ*v*(1+w)) ≤ F) :
    quote m k B t e κ ≤ F := by
  unfold quote unit
  have h := (exp_pos _).le.trans hv
  refine le_trans ?_ hf
  apply mul_le_mul_of_nonneg_left _ (by split <;> norm_num)
  have hc : 0 ≤ 1/t * Cup.factor κ := by unfold Cup.factor; positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv hc) (add_le_add_left hw _) (by positivity)
    (mul_nonneg hc h)

theorem radial (hs : Mirror K.H.weight K.V.weight)
    (hb : Bound (face K.H.weight K.V.weight m k) t R e)
    (hc : Cup.Focus (face K.H.weight K.V.weight m k) t R e κ)
    (hn : 0 < m+k) (hr : (m+k:ℕ)*(R-1/t) ≤ billRate m k A U V)
    (hf : quote m k B t e κ ≤ F) :
    Line K A U V B m k F := by
  intro z hz q p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
  have ht := two_sides hs hb hc hn hr hz q p
  unfold mass at ht ⊢
  by_cases hk : m=0 ∨ k=0
  · simp only [tab,quote,if_pos hk,add_zero,sum_add_distrib,one_mul]
    exact ht true
  simp only [tab,quote,if_neg hk,sum_add_distrib]
  have hp := ht true
  have hq := ht false
  simp only [Bool.not_true,Bool.not_false] at hp hq
  linarith only [hp,hq]

variable {u : ℕ → ℝ}
def Table (K : Kernel h w X Y d) (A U V B : ℝ) (n : ℕ) (F : ℝ) :=
  ∀ z, |z| ≤ B → ∀ q, mass univ q (fun S => ∑ p, charge K A U V B z n S p) ≤
    (Fintype.card (Label h w)).choose q * F

theorem table (hs : ∀ i ≤ n, Line K A U V B i (n-i) (u i))
    (hf : (h:ℝ)*w*(∑ i ∈ range (n+1), u i) ≤ F) :
    Table K A U V B n F := by
  intro z hz q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
  let M := ((Fintype.card (Label h w)).choose q:ℝ)
  have ht (p : Label h w) :
      mass univ q (fun S => charge K A U V B z n S p) ≤ M*(∑ i ∈ range (n+1), u i) := by
    unfold mass charge
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun i hi => hs i (Nat.le_of_lt_succ (mem_range.mp hi)) z hz q p
  unfold mass
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) (fun p _ => ht p)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul]
  simp only [M,Fintype.card_prod,Fintype.card_fin]
  ring


open Large.Cert
variable {a b : Cert.Grid} {Q : ℕ}

theorem line (ha : K.H.weight = Cert.value Q a) (hb : K.V.weight = Cert.value Q b)
    (hs : Mirror K.H.weight K.V.weight)
    (hQ : 0 < Q) (hn : 0 < m+k)
    (C : Receipt h w (2*Q*(m+k)) (Seal.side h w m k a b) R e)
    (ht : (C.U/C.D:ℝ) = t)
    (hr : (m+k:ℕ)*(R-1/t) ≤ billRate m k A U V)
    (hc : Cup.Focus (I:=Label h w) (Cert.value (2*Q*(m+k)) (Seal.side h w m k a b)) t R e κ)
    (hf : quote m k B t e κ ≤ F) :
    Line K A U V B m k F := by
  have he := Seal.equal ha hb hQ hn
  have skew : ∃ σ : Label h w → Label h w, Function.Involutive σ ∧
      ∀ i, Cert.value (2*Q*(m+k)) (Seal.side h w m k a b) (σ i) =
        -Cert.value (2*Q*(m+k)) (Seal.side h w m k a b) i := by
    rw [← he]
    exact ⟨_,offset_twice m k,fun i => by rw [face,face,hs.skew,neg_div]⟩
  apply radial (κ:=κ) hs _ (by rw [he]; exact hc) hn hr hf
  rw [he,← ht]
  exact (C.pack (by positivity) skew).ok

end Gale

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.Gale.table
#print axioms Kasumi.Grid.Deep.Tide.Gale.line
