import PencilCoordinates

/-! The first unmatched statistic is transported exactly, including its sign and normalization. -/
noncomputable section
namespace Kasumi.Buried.Moment.Pencil
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

theorem shifted (S T A B : Train a) (k : ℕ) :
    orientation (joinRows S B) (joinRows T A) k =
    orientation S T k - orientation A B k := by
  simp only [orientation,lastGap,cross_sum]
  ring

variable (hp : Pair N S T) (hq : Pair N A B) (he : offset S T=offset A B)
    (hd : offset S T≠0)
include hp hq he hd

omit hd in
theorem coefficient_identity (hk : k≤N) :
    coeffs (joinRows T A).points (N+k)-coeffs (joinRows S B).points (N+k)=
      offset S T*(coeffs A.points k-coeffs S.points k) := by
  have hx : (joinRows S B).points.length=N+N := by simp [joinRows,hp.left,hq.right]
  have hy : (joinRows T A).points.length=N+N := by simp [joinRows,hp.right,hq.left]
  have hv := at_coefficient hp hq he (N+N-(N+k))
  rw [coeff _ hx (by omega),coeff _ hy (by omega)] at hv
  rw [show N+N-(N+k)=N-k by omega,coeff _ hp.left hk,coeff _ hq.left hk] at hv
  linear_combination -hv

theorem transfer (hk : k≤N) (hk' : 0<k) (hm : Matches (k-1) S A) :
    (k:ℝ)*(orientation S T (N+k)-orientation A B (N+k))=
      (N+k:ℕ)*offset S T*orientation S A k := by
  have hh := (coordinates hp hq he hd (by omega : k-1≤N)).mpr hm
  rw [show N+(k-1)=N+k-1 by omega,agree_iff] at hh
  have h := kth (by omega : 0<N+k) hh
  rw [coefficient_identity hp hq he hk,shifted] at h
  rw [←h,←kth hk' hm]
  ring

end Kasumi.Buried.Moment.Pencil
#print axioms Kasumi.Buried.Moment.Pencil.shifted
#print axioms Kasumi.Buried.Moment.Pencil.coefficient_identity
#print axioms Kasumi.Buried.Moment.Pencil.transfer
