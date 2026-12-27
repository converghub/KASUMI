import MomentBand

/-! A decreasing convex normalized derivative and a reciprocal majorant on the half-line. Only the enlarged interval used in the extremum proof will need this continuation. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

structure Curve (l : ℝ) (N : ℕ) (D : Jet) : Prop where
  regular : ∀ i, i+1<N → ∀ x, l≤x →
    HasStrictDerivAt (D i) (-((i:ℝ)+1)*D (i+1) x) x
  anti : StrictAntiOn (D (N-1)) (Ioi l)
  curved : ∀ x y z, l<x → x<y → y<z →
      (z-x)*D (N-1) y < (z-y)*D (N-1) x+(y-x)*D (N-1) z
  decay : ∃ c : ℝ, 0<c ∧ StrictAntiOn (join pole D c (-1) (N-1)) (Ioi l)

variable (h : Curve a.lo N D)
include h

theorem restricted_chain : Chain a N D :=
  fun i hi x hx => h.regular i hi x hx.1

theorem restricted_anti : StrictAntiOn (D (N-1)) (Ioo a.lo a.hi) :=
  h.anti.mono (fun _ hp => hp.1)

theorem restricted_strong : Strong a (D (N-1)) := fun x y z hl hm hu _ => h.curved x y z hl hm hu

theorem inv_control {c : ℝ} (hd : StrictAntiOn (join pole D c (-1) (N-1)) (Ioi a.lo))
    (ha : a.lo<a.hi) (hn : 2≤N) (hp : Pair N S T) (hg : inverse T ≤ inverse S) :
    diff D S T ≤ c*(inverse S-inverse T) := by
  have he := (comparison ha hn (join_chain (pole_chain a N) (restricted_chain h) c (-1))
    (hd.mono (fun _ hw => hw.1)) hp hg).1
  rw [join_diff,pole_diff] at he
  linarith only [he]

theorem direction (ha : a.lo<a.hi) (hn : 2≤N) (hp : Pair N S T)
    (hg : 0<diff D S T) : inverse T < inverse S := by
  by_contra! he
  have hv := (comparison ha hn (restricted_chain h) (restricted_anti h) (swapped hp) he).1
  rw [diff_swap] at hv
  linarith only [hg,hv]

theorem below_peak {c G M : ℝ} (hc : 0<c)
    (hd : StrictAntiOn (join pole D c (-1) (N-1)) (Ioi a.lo))
    (ha : a.lo<a.hi) (hn : 2≤N) (hp : Pair N S T) (hm : |lastGap N S T| ≤ M)
    (h₀ : 0<G) (hg : G≤diff D S T) :
    ∀ p ∈ S.points ++ T.points, p<M/(G/c) := by
  have hu := direction h ha hn hp (h₀.trans_le hg)
  have hv := inv_control h hd ha hn hp hu.le
  exact cannot_escape (by omega) hp.left hp.right hp.matches' (div_pos h₀ hc)
    ((div_le_iff₀' hc).mpr (hg.trans hv)) hm

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.restricted_chain
#print axioms Kasumi.Buried.Moment.restricted_anti
#print axioms Kasumi.Buried.Moment.restricted_strong
#print axioms Kasumi.Buried.Moment.inv_control
#print axioms Kasumi.Buried.Moment.direction
#print axioms Kasumi.Buried.Moment.below_peak
