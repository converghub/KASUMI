import MomentLargest
import MomentRigid

/-! All maximizers are exactly the same two equal-weight cosine spectra, up to permutation. The upper pressure in the candidate row need not equal the ambient upper bound. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}
variable (h : Curve a.lo N D) (hl : b.lo=a.lo) (hb : b.lo < b.hi)
    (hn : 2≤N) (hp : Pair N S T) (hm : |lastGap N S T|≤amplitude b N)
include h hl hb hn hp hm

theorem noisy_rigid (he : diff D S T=extremum b N D) :
    S.points.Perm (ringTrain b N 0).points ∧ T.points.Perm (ringTrain b N Real.pi).points := by
  let C : Range := ⟨a.lo,a.hi+1,a.strong,a.valid.trans (by linarith)⟩
  have ha : a.hi < C.hi := by change a.hi<a.hi+1; linarith
  have ha' : C.lo<C.hi := a.valid.trans_lt ha
  have hd : Curve b.lo N D := hl.symm ▸ h
  have hc : Curve C.lo N D := h
  let U := rebase S C le_rfl ha.le
  let V := rebase T C le_rfl ha.le
  have hp' : Pair N U V := widen (b:=C) hp le_rfl ha.le
  have he' : diff D U V=extremum b N D := he
  have hh := direction hc ha' hn hp' (he'.symm ▸
    positive_extremum hb hn (restricted_chain hd) (restricted_anti hd))
  have hu : small N U V := is_maximum hn (restricted_chain hc) (restricted_strong hc) hp' hm
    (fun _ _ ht hg => (noisy_signed (a:=C) hc hl hb hn ht hg).trans_eq he'.symm)
  have hv : ∀ p ∈ U.points ++ V.points, p < C.hi := by
    intro p hz
    have hz' : Admits a p := (List.mem_append.mp hz).elim (S.valid p) (T.valid p)
    exact hz'.2.trans_lt ha
  obtain ⟨Y,Z,hy,hz,hx⟩ := fits_shorter (a:=C) (b:=b) hl hn hp' hh hm hu hv
  change Y.points=S.points at hy
  change Z.points=T.points at hz
  rw [←hy,←hz]
  apply rigid hb hn (restricted_chain hd) (restricted_anti hd) hx
  rw [diff,hy,hz]
  exact he

theorem noisy_iff :
    diff D S T=extremum b N D ↔
      S.points.Perm (ringTrain b N 0).points ∧ T.points.Perm (ringTrain b N Real.pi).points := by
  refine ⟨noisy_rigid h hl hb hn hp hm,?_⟩
  rintro ⟨h₁,h₂⟩
  exact congrArg₂ (fun x y : ℝ => x-y) ((h₁.map (D 0)).sum_eq) ((h₂.map (D 0)).sum_eq)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.noisy_rigid
#print axioms Kasumi.Buried.Moment.noisy_iff
