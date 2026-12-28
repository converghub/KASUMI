import DriftDiscount

noncomputable section
namespace Kasumi.Grid.Deep.Tide.Profile
open Finset Real Large Extra

variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Track Band
variable {X Y d A U V t R e κ B : ℝ} {m k n : ℕ} {K : Kernel h w X Y d}

/-- Both tilts are evaluated at the *same* population size. -/
theorem cap_pair {x : ℕ} (hx : x ≤ 86) {u p : ℝ} {r : Ray}
    (ha : u*B/43 = r.a/(denom:ℝ)) (hc : p ≤ r.c/(unit:ℝ)) :
    p * (exp (-(u*(B-ratioAt x*B))) + exp (-(u*(B- -(ratioAt x*B))))) ≤
      r.rate x/(unit:ℝ) := by
  have eq₁ : u*(B-ratioAt x*B) = ((r.a*(86-x):ℕ):ℝ)/denom := by
    rw [Nat.cast_mul,Nat.cast_sub hx]
    unfold ratioAt
    norm_num
    rw [mul_comm (r.a:ℝ),mul_div_assoc,← ha]
    ring
  have eq₂ : u*(B- -(ratioAt x*B)) = ((r.a*x:ℕ):ℝ)/denom := by
    rw [Nat.cast_mul]
    unfold ratioAt
    rw [mul_comm (r.a:ℝ),mul_div_assoc,← ha]
    ring
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [eq₁,eq₂,div_mul_eq_mul_div,mul_add,Ray.rate,Nat.cast_add]
  exact div_le_div_of_nonneg_right (add_le_add (discount_le ..) (discount_le ..))
    (Nat.cast_nonneg _)

def Line (K : Kernel h w X Y d) (A U V B : ℝ) (m k : ℕ) (r : Ray) :=
  ∀ x ≤ 86, ∀ (q : ℕ) (p : Label h w),
    mass univ q (fun S => Gale.tab K A U V B (ratioAt x*B) m k S p) ≤
      (Fintype.card (Label h w)).choose q * (r.rate x/(unit:ℝ))

variable {r : Ray} {α : ℝ}

theorem radial (hs : Mirror K.H.weight K.V.weight)
    (hb : Bound (face K.H.weight K.V.weight m k) t R e)
    (hc : Cup.Focus (face K.H.weight K.V.weight m k) t R e κ)
    (hn : 0 < m+k) (hr : (m+k:ℕ)*(R-1/t) ≤ billRate m k A U V)
    (ha : (t*m/(m+k:ℕ))*B/43 = r.a/(denom:ℝ))
    (hf : (if m=0 ∨ k=0 then (1:ℝ) else 2)*((1/t)*Cup.factor κ*exp (-e)) ≤ r.c/(unit:ℝ)) :
    Line K A U V B m k r := by
  intro x hx q p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap_pair hx ha hf) (Nat.cast_nonneg _))
  have ht := Gale.fee_sum (B:=B) (z:=ratioAt x*B) hs hb hc hn hr q p
  unfold mass at ht ⊢
  have hp := ht true true
  have hq := ht false false
  have hr' := ht true false
  have hu := ht false true
  simp only [Gale.wind,if_true,Bool.false_eq_true,if_false] at hp hq hr' hu
  by_cases hk : m=0 ∨ k=0
  · simp only [Gale.tab,if_pos hk,add_zero,sum_add_distrib,one_mul]
    linarith only [hp,hq]
  simp only [Gale.tab,if_neg hk,sum_add_distrib]
  linarith only [hp,hq,hr',hu]

open Large.Cert
variable {a b : Cert.Grid} {Q : ℕ}

theorem line (ha : K.H.weight = Cert.value Q a) (hb : K.V.weight = Cert.value Q b)
    (hs : Mirror K.H.weight K.V.weight)
    (hQ : 0 < Q) (hn : 0 < m+k)
    (C : Receipt h w (2*Q*(m+k)) (Seal.side h w m k a b) R e)
    (ht : (C.U/C.D:ℝ) = t)
    (hr : (m+k:ℕ)*(R-1/t) ≤ billRate m k A U V)
    (hc : Cup.Focus (I:=Label h w) (Cert.value (2*Q*(m+k)) (Seal.side h w m k a b)) t R e κ)
    (he' : exp (-e) ≤ α)
    (ha' : (t*m/(m+k:ℕ))*B/43 = r.a/(denom:ℝ))
    (hf : (if m=0 ∨ k=0 then (1:ℝ) else 2)*((1/t)*Cup.factor κ*α) ≤ r.c/(unit:ℝ)) :
    Line K A U V B m k r := by
  have he := Seal.equal ha hb hQ hn
  have skew : ∃ σ : Label h w → Label h w, Function.Involutive σ ∧
      ∀ i, Cert.value (2*Q*(m+k)) (Seal.side h w m k a b) (σ i) =
        -Cert.value (2*Q*(m+k)) (Seal.side h w m k a b) i := by
    rw [← he]
    exact ⟨_,offset_twice m k,fun i => by rw [face,face,hs.skew,neg_div]⟩
  refine radial (κ:=κ) hs ?_ (by rw [he]; exact hc) hn hr ha' ?_
  · rw [he,← ht]
    exact (C.pack (by positivity) skew).ok
  refine le_trans ?_ hf
  apply mul_le_mul_of_nonneg_left _ (by split <;> norm_num)
  obtain ⟨_,_,hκ⟩ := hc.2
  have hk := (exp_pos _).le.trans hκ
  have hpos : 0 < t := by rw [← ht]; exact div_pos (by exact_mod_cast C.numer) (by exact_mod_cast C.denom)
  exact mul_le_mul_of_nonneg_left he' (by unfold Cup.factor; positivity)


def subtotal (rays : ℕ → Ray) (n x : ℕ) := ∑ i ∈ range (n+1), (rays i).rate x

def Table (K : Kernel h w X Y d) (A U V B : ℝ) (n : ℕ) (rays : ℕ → Ray) :=
  ∀ x ≤ 86, ∀ q, mass univ q (fun S => ∑ p, Gale.charge K A U V B (ratioAt x*B) n S p) ≤
    (Fintype.card (Label h w)).choose q * ((h:ℝ)*w*(subtotal rays n x/(unit:ℝ)))

theorem table {rays : ℕ → Ray} (hs : ∀ i ≤ n, Line K A U V B i (n-i) (rays i)) :
    Table K A U V B n rays := by
  intro x hx q
  let M := ((Fintype.card (Label h w)).choose q:ℝ)
  have ht (p : Label h w) :
      mass univ q (fun S => Gale.charge K A U V B (ratioAt x*B) n S p) ≤
        M*(subtotal rays n x/(unit:ℝ)) := by
    unfold mass Gale.charge subtotal
    rw [sum_comm,Nat.cast_sum,sum_div,mul_sum]
    exact sum_le_sum fun i hi => hs i (Nat.le_of_lt_succ (mem_range.mp hi)) x hx q p
  unfold mass
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) (fun p _ => ht p)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul]
  simp only [M,Fintype.card_prod,Fintype.card_fin]
  ring

end Kasumi.Grid.Deep.Tide.Profile
#print axioms Kasumi.Grid.Deep.Tide.Profile.line
#print axioms Kasumi.Grid.Deep.Tide.Profile.table
