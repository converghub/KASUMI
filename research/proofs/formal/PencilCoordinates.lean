import PencilCross

/-! Equal signed differences through N+K are equivalent to K shared power sums when the common Nth difference is nonzero. -/
noncomputable section
namespace Kasumi.Buried.Moment.Pencil
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

def agree (r : ℕ) (S T A B : Train a) :=
  ∀ i≤r, lastGap i S T=lastGap i A B

theorem agree_iff : agree k S T A B ↔ Matches k (joinRows S B) (joinRows T A) := by
  unfold agree Matches lastGap
  simp only [cross_sum]
  exact ⟨fun h i hi => by linarith only [h i hi],fun h i hi => by linarith only [h i hi]⟩

variable (hp : Pair N S T) (hq : Pair N A B) (he : offset S T=offset A B)
include hp hq he

theorem at_coefficient (k : ℕ) :
    (prodP (joinRows S B).points).coeff k-(prodP (joinRows T A).points).coeff k=
    offset S T*((prodP S.points).coeff k-(prodP A.points).coeff k) := by
  rw [←coeff_sub,identity hp hq he,coeff_C_mul,coeff_sub]

theorem coordinates (hd : offset S T≠0) (hk : K≤N) :
    agree (N+K) S T A B ↔ Matches K S A := by
  have hx : (joinRows S B).points.length=N+N := by simp [joinRows,hp.left,hq.right]
  have hy : (joinRows T A).points.length=N+N := by simp [joinRows,hp.right,hq.left]
  rw [agree_iff,←leading_iff hx hy (by omega),←leading_iff hp.left hq.left hk]
  constructor
  · intro h i hi
    have hu := h (N+i) (by omega)
    have hw := at_coefficient hp hq he (N+N-(N+i))
    rw [hu,sub_self,show N+N-(N+i)=N-i by omega] at hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hw.symm).resolve_left hd)
  intro h i hi
  apply sub_eq_zero.mp
  rw [at_coefficient hp hq he]
  rcases le_total i N with h'|h'
  · rw [match_top hp.left hq.left (show N≤N+N-i by omega),sub_self,mul_zero]
  rw [show N+N-i=N-(i-N) by omega,h _ (by omega),sub_self,mul_zero]

end Kasumi.Buried.Moment.Pencil
#print axioms Kasumi.Buried.Moment.Pencil.agree_iff
#print axioms Kasumi.Buried.Moment.Pencil.at_coefficient
#print axioms Kasumi.Buried.Moment.Pencil.coordinates
