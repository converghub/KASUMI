import BuriedWeakBinarySolve

/-! Matching lower bound against any decoder of n bits. Even allowing the best codeword separately for each pressure does not improve the joint worst-case error. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable (a : Range) (L : I → ℝ) (i : I) (n : ℕ)

abbrev PackingIndex (n : ℕ) := Fin (2^n+1)
def packPoint (k : PackingIndex n) := a.lo+k.val*(2*resolution n a.lo a.hi)

theorem resolution_nonnegative : 0 ≤ resolution n a.lo a.hi :=
  div_nonneg (div_nonneg (sub_nonneg.mpr a.valid) (by norm_num)) (by positivity)

theorem pack_width :
    ((2^n : ℕ):ℝ)*(2*resolution n a.lo a.hi) = a.hi-a.lo := by
  unfold resolution
  push_cast
  field_simp
  ring

theorem pack_inside (k : PackingIndex n) : Admits a (packPoint a n k) := by
  have hr := resolution_nonnegative a n
  have he : (k.val : ℝ) ≤ ((2^n : ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
  have h := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2*resolution n a.lo a.hi)
  rw [pack_width] at h
  unfold packPoint
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem pack_apart (b c : PackingIndex n) (hlt : b.val < c.val) :
    2*binaryRadius a i n ≤ output L i (packPoint a n c) - output L i (packPoint a n b) := by
  have he : (b.val:ℝ)+1 ≤ c.val := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hr := resolution_nonnegative a n
  have hx := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2*resolution n a.lo a.hi)
  have hy := mul_le_mul_of_nonneg_left hx (SlipShock.j_pos i).le
  unfold binaryRadius output packPoint
  linarith

theorem pack_conflict {R : ℝ} (decode : Bits n → ℝ × ℝ)
    (encode : PackingIndex n → Bits n)
    (h : ∀ k, jointError L i (decode (encode k)).1 (decode (encode k)).2 (packPoint a n k) ≤ R)
    (b c : PackingIndex n) (hlt : b.val < c.val) (he : encode b=encode c) :
    binaryRadius a i n ≤ R := by
  have h₁ := (le_abs_self _).trans ((estimate_miss L i _ _ _).trans (h b))
  have h₂ := (neg_le_abs _).trans ((estimate_miss L i _ _ _).trans (h c))
  rw [he] at h₁
  linarith only [h₁,h₂,pack_apart a L i n b c hlt]

theorem bit_minimax : IsLeast (bitRisk a L i n) (binaryRadius a i n) := by
  refine ⟨code_attains a L i n,?_⟩
  rintro R ⟨decode,h⟩
  choose encode he using fun k => h _ (pack_inside a n k)
  have hc : Fintype.card (Bits n) < Fintype.card (PackingIndex n) := by
    simp [Bits,PackingIndex,Fintype.card_fun]
  obtain ⟨b,c,hne,hbc⟩ := Fintype.exists_ne_map_eq_of_card_lt encode hc
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt|hlt
  · exact pack_conflict a L i n decode encode he b c hlt hbc
  exact pack_conflict a L i n decode encode he c b hlt hbc.symm

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.resolution_nonnegative
#print axioms Kasumi.BuriedWeak.pack_width
#print axioms Kasumi.BuriedWeak.pack_inside
#print axioms Kasumi.BuriedWeak.pack_apart
#print axioms Kasumi.BuriedWeak.pack_conflict
#print axioms Kasumi.BuriedWeak.bit_minimax
