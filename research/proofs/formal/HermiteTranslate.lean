import HermitePencil

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
variable {N : ℕ} {a : Range} {s ε : ℝ} {P R : ℕ → ℝ} {ps : List ℝ}

def row (N : ℕ) (P : ℕ → ℝ) := table (shiftPowers P) N

theorem origin (N : ℕ) (P : ℕ → ℝ) : row N P 0=1 := by
  induction N <;> simp_all [row,table,update]

theorem previous (n : ℕ) (h : ∀ i ≤ n, P i = powers ps i)  (j : ℕ) (hj : j ≤ n) :
    row n P j = coeffs ps j :=
  table_exact _ _ (fun _ hk => shift_exact _ _ (fun i hi => h i (hi.trans hk))) _ hj

theorem delta {m k : ℕ} (hk : m+k=N) (h : ∀ i < N, P i=R i) :
    translate P m k-translate R m k = (-1:ℝ)^m*(P N-R N) := by
  induction m generalizing k with
  | zero =>
    simp only [Nat.zero_add] at hk
    simp [hk,translate]
  | succ m ih =>
    rw [translate,translate,translate_equal (U:=R) m k
      (fun i hi => h i (by omega)),pow_succ]
    linear_combination -ih (k:=k+1) (by omega)

theorem conv_delta (hn : 0 < N) (h : ∀ i < N, P i=powers ps i) :
    convolution (shiftPowers P) (row (N-1) P) N -
    convolution (negatives ps) (coeffs ps) N =
      (-1:ℝ)^N*(P N-powers ps N) := by
  unfold convolution
  rw [←sum_sub_distrib,sum_eq_single 0]
  · rw [Nat.sub_zero,origin,coefficient_zero,mul_one,mul_one,
      ←shift_exact ps N (S:=powers ps) (fun _ _ => rfl)]
    exact delta (by omega) h
  · intro j hj hj₀
    have hl := mem_range.mp hj
    rw [previous _ (fun i hi => h i (by omega)) j (by omega),
      shift_exact ps _ (fun i hi => h i (by omega)),sub_self]
  intro h₀
  exact (h₀ (mem_range.mpr hn)).elim

theorem last_delta (hn : 0 < N) (h : ∀ i < N, P i=powers ps i) :
    N*(coeffs ps N-row N P N) = (-1:ℝ)^N*(P N-powers ps N) := by
  rw [←conv_delta hn h,Kasumi.Buried.newton]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hu : row (n+1) P (n+1) = -convolution (shiftPowers P) (row n P) (n+1)/↑(n+1:ℕ) := by
    simp [row,table,update]
  simp only [Nat.succ_eq_add_one,hu,Nat.add_sub_cancel]
  field_simp
  ring

theorem row_of_coeff (j : ℕ) (hj : j ≤ N) : row N P j = row j P j := by
  induction N with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rfl
  | succ n ih =>
    rcases hj.eq_or_lt with he|he
    · rw [he]
    rw [←ih (Nat.lt_succ_iff.mp he)]
    exact if_neg he.ne

theorem invert_row (h₀ : P 0=ps.length) (h : ∀ j < N, row N P j=coeffs ps j) :
    ∀ j < N, P j=powers ps j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with he|he
    · rw [he,h₀,zero_power]
    have hx := last_delta he (ps:=ps) (P:=P) (fun i hi => ih i hi (hi.trans hj))
    rw [←row_of_coeff j hj.le,h j hj,sub_self,mul_zero,eq_comm,mul_eq_zero] at hx
    exact sub_eq_zero.mp (hx.resolve_left (by simp))

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.origin
#print axioms Kasumi.Buried.Hermite.previous
#print axioms Kasumi.Buried.Hermite.delta
#print axioms Kasumi.Buried.Hermite.conv_delta
#print axioms Kasumi.Buried.Hermite.last_delta
#print axioms Kasumi.Buried.Hermite.row_of_coeff
#print axioms Kasumi.Buried.Hermite.invert_row
