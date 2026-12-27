import SparseInformation

/-! The error test needs only pairs whose interior supports fit the sensors that are simultaneously saturated. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

variable {o : ℝ} {I : Finset ℕ} {v : ℝ}

variable {ε τ z₀ : ℕ → ℝ} {t radius : ℝ}

def test (o : ℝ) (a : Range) (N : ℕ) (I : Finset ℕ) (ε : ℕ → ℝ) (t r : ℝ) :=
  ∀ S T : Train a, fits o N I (bands ε) S T → small (tight o I ε S T).card S T →
    32*t*(inverse S-inverse T) ≤ r

theorem size_at_optimum (hx₀ : o≤a.lo) (ho : optimal o N I (bands ε) S T) :
    small (tight o I ε S T).card S T := by
  rw [←active_iff ho.1]
  exact optimum_size hx₀ ho

theorem witness (hx₀ : o≤a.lo) (N : ℕ) (hv : valid I ε) :
    ∃ A B : Train a, optimal o N I (bands ε) A B ∧ small (tight o I ε A B).card A B := by
  obtain ⟨A,B,h,_⟩ := exists_optimum hx₀ (I:=I) (C:=bands ε) (fun _ _ => isClosed_Icc)
    (identical hv (ring_count a N 0))
  exact ⟨A,B,h,size_at_optimum hx₀ h⟩

theorem fixed_optimum (hx₀ : o≤a.lo) (ho : optimal o N I (bands ε) S T) (ht : 0≤t) :
    test o a N I ε t radius ↔ 32*t*(inverse S-inverse T)≤radius := by
  refine ⟨fun h => h _ _ ho.1 (size_at_optimum hx₀ ho),fun h A B hq _ => ?_⟩
  exact (mul_le_mul_of_nonneg_left (ho.2 _ _ hq) (by positivity : (0:ℝ)≤32*t)).trans h

theorem universal (hx₀ : o≤a.lo) (hv : valid I ε) (ht : 0≤t)
    (h : test o a N I ε t radius) (hp : fits o N I (bands ε) S T) :
    32*t*|inverse S-inverse T|≤radius := by
  obtain ⟨A,B,ho,_⟩ := witness hx₀ N hv
  apply le_trans _ ((fixed_optimum hx₀ ho ht).mp h)
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ)≤32*t)
  exact abs_sub_le_iff.mpr ⟨ho.2 S T hp,ho.2 T S (symmetric hp)⟩

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.size_at_optimum
#print axioms Kasumi.Buried.Moment.Sparse.witness
#print axioms Kasumi.Buried.Moment.Sparse.fixed_optimum
#print axioms Kasumi.Buried.Moment.Sparse.universal
