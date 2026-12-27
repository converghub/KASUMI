import BuriedTerminal
import StationaryMax

/-! Global solution of the equal-weight reciprocal extremum for N observations sharing N-1 power sums. The classical trapezoid identity supplies just the extremizers and their value. -/
noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial

open Real
variable {a : Range} {N : ℕ} (ha : a.lo < a.hi) (hn : 2 ≤ N)
  {A B : Train a} (hA : A.points.length=N) (hB : B.points.length=N)
  (hm : Matches (N-1) A B)
include ha hn hA hB hm

theorem largest :
    inverse A-inverse B ≤ splitRate a N := by
  obtain ⟨S,T,hs,ht,hk,hmax,hfew⟩ := stationary_max a N hn
  have he : inverse (ringTrain a N 0)-inverse (ringTrain a N π) ≤ inverse S-inverse T :=
    hmax _ _ (ring_count a N 0) (ring_count a N π) (ring_matches (by omega) _ _)
  have hv := sub_pos.mp ((sub_pos.mpr (ring_larger ha hn)).trans_le he)
  exact (hmax A B hA hB hm).trans_eq (finite_gap ha hn hs ht hk hv hfew)

theorem largest_abs :
    |inverse A-inverse B| ≤ splitRate a N := by
  have hh := largest ha hn hB hA (fun i hi => (hm i hi).symm)
  exact abs_sub_le_iff.mpr ⟨largest ha hn hA hB hm,hh⟩

theorem equality (he : inverse A-inverse B = splitRate a N) :
    prodP A.points=prodP (ringTrain a N 0).points ∧
    prodP B.points=prodP (ringTrain a N π).points := by
  have hv : inverse B < inverse A := sub_pos.mp (he.symm ▸ split_positive a N (by omega) ha)
  have hh (S T : Train a) (hs : S.points.length=N) (ht : T.points.length=N)
      (hk : Matches (N-1) S T) : inverse S-inverse T ≤ inverse A-inverse B :=
    (largest ha hn hs ht hk).trans_eq he.symm
  obtain ⟨U,hu,hfew⟩ := stationary_bound a N (N-1) (by omega) A B hA hB hm hh
  rcases permuted (tight_of_small ha (by omega) hA hB hm hv U hu hfew) (ring_tight ha hn)
    with heq|heq
  · exact heq
  rw [inverse_eq heq.1,inverse_eq heq.2] at hv
  exact (not_le_of_gt hv (ring_larger ha hn).le).elim

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.largest
#print axioms Kasumi.Buried.Extremal.largest_abs
#print axioms Kasumi.Buried.Extremal.equality
