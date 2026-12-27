import SparseGauge

/-! Sensor i reads power i+1. Include i=0 with zero uncertainty because the first power is already observed in the gross internal energy. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

variable {o : ℝ} {I : Finset ℕ} {v : ℝ}

variable {ε τ z₀ : ℕ → ℝ} {t radius : ℝ}

def bands (ε : ℕ → ℝ) (i : ℕ) := Icc (-(2*ε i)) (2*ε i)
def valid (I : Finset ℕ) (ε : ℕ → ℝ) :=
  0∈I ∧ ε 0=0 ∧ ∀ i∈I, 0≤ε i
def tight (o : ℝ) (I : Finset ℕ) (ε : ℕ → ℝ) (S T : Train a) := by
  classical
  exact I.filter (fun i => |contrast o (i+1) S T|=2*ε i)

theorem band_iff : x∈bands ε k ↔ |x|≤2*ε k := abs_le.symm

theorem active_iff (h : fits o N I (bands ε) S T) :
    active o I (bands ε) S T=tight o I ε S T := by
  classical
  unfold active tight
  refine Finset.filter_congr ?_
  intro i hi
  rw [bands,interior_Icc,←show |contrast o (i+1) S T|<2*ε i ↔
      contrast o (i+1) S T ∈ Ioo (-(2*ε i)) (2*ε i) from abs_lt,not_lt]
  have hl := band_iff.mp (h.2.2 i hi)
  exact ⟨fun hh => hl.antisymm hh,fun he => he.ge⟩

theorem symmetric (h : fits o N I (bands ε) S T) : fits o N I (bands ε) T S := by
  refine ⟨h.2.1,h.1,?_⟩
  intro i hi
  rw [band_iff,contrast,abs_sub_comm]
  exact band_iff.mp (h.2.2 i hi)

theorem at_one (S : Train a) (o : ℝ) :
    powersAt o S 1=powers S.points 1+S.points.length*(-o) := by
  simp only [powersAt,powers,pow_one,sub_eq_add_neg,test_add,test_constant]

theorem first (hv : valid I ε) (h : fits o N I (bands ε) S T) : Matches 1 S T := by
  intro i hi
  interval_cases i
  · exact Pencil.zero_match h.1 h.2.1
  have hh := band_iff.mp (h.2.2 0 hv.1)
  rw [hv.2.1,mul_zero,abs_nonpos_iff,contrast,sub_eq_zero,at_one,at_one,h.1,h.2.1,add_left_inj] at hh
  exact hh

theorem identical (hv : valid I ε) (h : S.points.length=N) : fits o N I (bands ε) S S := by
  refine ⟨h,h,?_⟩
  intro i hi
  rw [band_iff,contrast,sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (hv.2.2 i hi)

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.band_iff
#print axioms Kasumi.Buried.Moment.Sparse.active_iff
#print axioms Kasumi.Buried.Moment.Sparse.symmetric
#print axioms Kasumi.Buried.Moment.Sparse.at_one
#print axioms Kasumi.Buried.Moment.Sparse.first
#print axioms Kasumi.Buried.Moment.Sparse.identical
