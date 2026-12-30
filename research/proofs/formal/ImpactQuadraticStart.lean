import ImpactQuadraticTermination

/-! Initialization from a single measurement, with no lower bound on the distance to either endpoint. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {μ : ℝ} {b c : Basis ι} {i : ι}


def seed (Z : ι → Row) (i : ι) : Basis ι :=
  ⟨-eval (Z i) 0 (center (Z i)) / (Z i).d, center (Z i),⟨i,i,i,1,1,1⟩⟩

theorem one_row {z : Row} (h : 0 < z.k) (hd : z.d ≠ 0) :
    eval z (-eval z 0 (center z) / z.d) (center z) = 0 ∧
      gx z (center z) = 0 ∧ gy z (center z) = 0 := by
  refine ⟨?_,?_,?_⟩
  · unfold eval
    rw [mul_div_cancel₀ _ hd]
    ring
  · simp [gx,center,mul_div_cancel₀ _ h.ne']
  · simp [gy,center,mul_div_cancel₀ _ h.ne']

theorem initial (ht : 0 < t) (hz : Curvature t Z) (hd : 0 < μ*(Z i).d) :
    Optimal Z μ (seed Z i) := by
  have he := right_ne_zero_of_mul hd.ne'
  have hk := (mul_pos ht (abs_pos.mpr he)).trans_le (hz i)
  obtain ⟨hu,hx,hy⟩ := one_row hk he
  refine ⟨⟨?_,one_pos,one_pos,one_pos,hu,hu,hu,?_,?_⟩,?_⟩
  · intro j
    fin_cases j <;> exact hu.ge
  · change 1*gx (Z i) (center (Z i))+1*gx (Z i) (center (Z i))+1*gx (Z i) (center (Z i))=0
    simp [hx]
  · change 1*gy (Z i) (center (Z i))+1*gy (Z i) (center (Z i))+1*gy (Z i) (center (Z i))=0
    simp [hy]
  simp only [mass,seed,one_mul,mul_add]
  exact add_pos (add_pos hd hd) hd

theorem finite_pivot [Fintype ι] (ht : 0 < t) (hz : Curvature t Z)
    (hv : Strict Z v) (hd : 0 < μ*(Z i).d) :
    (∃ run : ℕ → Basis ι, run 0 = seed Z i ∧ ∀ n, Step Z μ (run n) (run (n+1))) ∧
    ∀ run : ℕ → Basis ι, run 0 = seed Z i → (∀ n, Step Z μ (run n) (run (n+1))) →
      ∃ n < (Fintype.card ι)^3, Extreme Z μ (run n).u (run n).r ∧
        ∀ m, n ≤ m → run m = run n := by
  have h := initial ht hz hd
  refine ⟨iterate ht hz hv h,?_⟩
  intro run h0 hr
  obtain ⟨n,hn,he,hm,hf⟩ := finite_termination ht hz run (h0.symm ▸ h) hr
  refine ⟨n,hn,⟨he.feasible,?_⟩,hf⟩
  intro x y hy
  rw [same_order hm,←sub_nonneg,←mul_sub]
  exact signed_gap ht hz he hy

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.one_row
#print axioms Kasumi.Impact.Envelope.Quadratic.initial
#print axioms Kasumi.Impact.Envelope.Quadratic.finite_pivot
