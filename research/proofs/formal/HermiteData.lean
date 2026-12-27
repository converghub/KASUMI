import HermiteTranslate

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
variable {N : ℕ} {a : Range} {s ε : ℝ} {P R : ℕ → ℝ} {ps : List ℝ}
open SlipShock (I)
variable {A : Train a} (D : ℝ) (b : ℝ → ℝ) (y α : ℝ)
  (hn : 0 < N) (hs : 0 ≤ s)

def computed (a : Range) (N : ℕ) (s : ℝ) (R : ℕ → ℝ) := row N (decode a s R)
def Agrees (A : Train a) (s : ℝ) (N : ℕ) (R : ℕ → ℝ) :=
  ∀ j < N, R j=scan D b y α A s j

include hs
theorem scan_iff : Agrees D b y α A s N R ↔ ∀ j < N, decode a s R j=powers A.points j := by
  constructor
  · intro h j hj
    rw [decode_depends s j (V:=scan D b y α A s) (fun k hk => h k (hk.trans_lt hj)),
        decoded _ _ _ _ _ _ _ hs]
  intro h j
  induction j with
  | zero =>
    intro hj
    have ht := (h _ hj).trans (decoded D b y α A s 0 hs).symm
    rw [decode,decode] at ht
    linarith only [ht]
  | succ j ih =>
    intro hj
    have hl := Nat.lt_of_succ_lt hj
    have ht := (h _ hj).trans (decoded D b y α A s (j+1) hs).symm
    rw [decode,decode,ih hl,h j hl,decoded _ _ _ _ _ _ _ hs,sub_left_inj] at ht
    have hp := lag_pos a hs
    have hv := (div_left_inj' (show 2*lag a s ≠ 0 by positivity)).mp ht
    exact sub_left_inj.mp hv

theorem prefix_iff (h₀ : R 0 = 4*N) (hA : A.points.length=N) :
    Agrees D b y α A s N R ↔ ∀ j < N, computed a N s R j = coeffs A.points j := by
  rw [scan_iff D b y α hs]
  constructor
  · intro h j hj
    rw [computed,row_of_coeff j hj.le]
    exact previous j (fun i hi => h i (hi.trans_lt hj)) j le_rfl
  intro h
  exact invert_row (by rw [decode,h₀,hA]; ring) h

include hn
theorem final_change (h : Agrees D b y α A s N R) :
    2*lag a s*(decode a s R N - powers A.points N) = R N-scan D b y α A s N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp := lag_pos a hs
  rw [decode,h n (Nat.lt_succ_self n),(scan_iff D b y α hs).mp h n (Nat.lt_succ_self n)]
  have hh := scan_update D b y α A s n
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)]
  linear_combination hh

theorem distance (hA : A.points.length=N) (h : Agrees D b y α A s N R) :
    |scan D b y α A s N-R N| = 2*lag a s*N*|product A-computed a N s R N| := by
  have he := congrArg abs (last_delta hn ((scan_iff D b y α hs).mp h))
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (N:ℝ) by positivity),abs_mul,abs_pow,abs_neg,
      abs_one,one_pow,one_mul] at he
  have hp := lag_pos a hs
  rw [abs_sub_comm,←final_change D b y α hn hs h,abs_mul,
    abs_of_pos (show 0 < 2*lag a s by positivity),product,hA,computed,mul_assoc (2*lag a s),he]

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.scan_iff
#print axioms Kasumi.Buried.Hermite.prefix_iff
#print axioms Kasumi.Buried.Hermite.final_change
#print axioms Kasumi.Buried.Hermite.distance
