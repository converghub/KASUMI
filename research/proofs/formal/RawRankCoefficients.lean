import RawRankMirror

/-! Read the monic product in ascending order. The existing elementary symmetric polynomials supply all coefficients. -/
namespace Kasumi.RawRank
variable {s t x y z q : ℝ} {A B : List ℝ} {n k : ℕ}

noncomputable def coeff (A : List ℝ) := Buried.coeffs (A.map fun a => -a-3)

theorem zero (A : List ℝ) : coeff A 0=1 := Buried.coefficient_zero _

theorem add_root (x : ℝ) (A : List ℝ) (n : ℕ) :
    coeff (x::A) (n+1)=coeff A (n+1)-x*coeff A n := by
  simp only [coeff,List.map_cons,Buried.coeffs]
  ring

theorem high (A : List ℝ) : coeff A (A.length+1)=0 :=
  Buried.above _ _ (by simp)

theorem symmetric (hp : A.Perm B) (n : ℕ) : coeff A n=coeff B n := by
  induction hp generalizing n with
  | nil => rfl
  | cons x ht ih => cases n <;> simp only [zero,add_root,ih]
  | swap x y A =>
    rcases n with _|(_|n)
    · rw [zero,zero]
    · simp only [add_root,zero]; ring
    simp only [add_root]; ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ n).trans (ih₂ n)

theorem reflect (A : List ℝ) (n : ℕ) :
    coeff (flip A) n=(-1:ℝ)^n*coeff A n := by
  induction A generalizing n with
  | nil =>
    cases n with
    | zero => simp [zero]
    | succ n => simp [coeff,flip,Buried.coeffs]
  | cons x A ih =>
    cases n with
    | zero => simp [zero]
    | succ n =>
      rw [show flip (x::A)= -x::flip A from rfl,add_root,add_root,ih,ih,pow_succ]
      ring

def down (n : ℕ) (f : ℕ → ℝ) := (List.range n).reverse.map f

noncomputable def sequence (A : List ℝ) := down (A.length+1) (coeff A)

theorem descend (n : ℕ) (f : ℕ → ℝ) :
    down (n+1) f=f n::down n f := by simp [down,List.range_succ]

theorem seq_size (A : List ℝ) : (sequence A).length=A.length+1 := by simp [sequence,down]

theorem seq_nonzero (A : List ℝ) : ∃ x∈sequence A, x≠0 := by
  refine ⟨1,?_,one_ne_zero⟩
  rw [sequence,down,List.mem_map]
  exact ⟨0,by simp,zero A⟩

theorem perm (hp : A.Perm B) : sequence A=sequence B := by
  rw [sequence,sequence,hp.length_eq,show coeff A=coeff B from funext (symmetric hp)]

end Kasumi.RawRank
#print axioms Kasumi.RawRank.zero
#print axioms Kasumi.RawRank.add_root
#print axioms Kasumi.RawRank.high
#print axioms Kasumi.RawRank.symmetric
#print axioms Kasumi.RawRank.reflect
#print axioms Kasumi.RawRank.descend
#print axioms Kasumi.RawRank.seq_size
#print axioms Kasumi.RawRank.seq_nonzero
#print axioms Kasumi.RawRank.perm
