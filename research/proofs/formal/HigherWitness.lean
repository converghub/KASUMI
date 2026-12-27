import HigherBoundary

/-! The full minimax obstruction is realized by two explicit trains. The same pair gives equality for every target. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {F : ι → Jet} {U : Set (ι → ℝ)} {e : ι → ℝ}

def row (hv : Admits a v) (N : ℕ) (φ : ℝ) :=
  rebase (ringTrain (chart a v) N φ) a le_rfl (sub hv)

theorem row_pair (hn : 2≤N) (hv : Admits a v) :
    Pair N (row hv N 0) (row hv N Real.pi) := by
  have he := pair_ring (chart a v) hn
  exact ⟨he.1,he.2,he.3⟩

theorem exact_value (hv : Admits a v) (N : ℕ) (D : Jet) :
    diff D (row hv N 0) (row hv N Real.pi)=arc a N D v := rfl

theorem threshold_eq (hv : Admits a v) :
    half (signal F (row hv N 0)) (signal F (row hv N Real.pi))=threshold a N F v := rfl

variable (h : ∀ i, Probe a N (F i)) (hn : 2≤N) (P : Noise U)
include h hn P

theorem example_at_limit :
    ∃ S T : Train a, compatible N F U S T ∧
      ∀ D, diff D S T=arc a N D (radiusPoint a N F U) := by
  have hh := (greatest h hn P).1
  exact ⟨_,_,⟨row_pair hn hh.1,hh.2⟩,fun _ => rfl⟩

theorem envelope (ha : a.lo<a.hi) (hD : Target a N D) :
    IsGreatest {r | ∃ S T : Train a, compatible N F U S T ∧ |diff D S T|=r}
      (arc a N D (radiusPoint a N F U)) := by
  obtain ⟨A,B,hp,he⟩ := example_at_limit h hn P
  refine ⟨⟨A,B,hp,?_⟩,?_⟩
  · rw [he,abs_of_nonneg (arc_nonneg hD.toResponse hn (greatest h hn P).1.1)]
  rintro _ ⟨S,T,hh,rfl⟩
  exact equivalent h hn P ha hh hD

theorem heat_envelope (ha : a.lo<a.hi) :
    IsGreatest {r | ∃ S T : Train a, compatible N F U S T ∧ |inverse S-inverse T|=r}
      (splitRate (chart a (radiusPoint a N F U)) N) := by
  simpa only [pole_diff,arc,pole_value hn] using envelope h hn P ha (heat a N)

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.row_pair
#print axioms Kasumi.Buried.Moment.Higher.exact_value
#print axioms Kasumi.Buried.Moment.Higher.threshold_eq
#print axioms Kasumi.Buried.Moment.Higher.example_at_limit
#print axioms Kasumi.Buried.Moment.Higher.envelope
#print axioms Kasumi.Buried.Moment.Higher.heat_envelope
