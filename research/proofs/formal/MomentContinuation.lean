import MomentComparison

/-! Clamp the highest normalized derivative outside the given compact interval, then integrate down from the left endpoint. Original readings are preserved exactly. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

open intervalIntegral

structure Smooth (a : Range) (N : ℕ) (D : Jet) : Prop where
  cont : ∀ i, i<N → ContinuousOn (D i) (Icc a.lo a.hi)
  der : ∀ i, i+1<N → ∀ x ∈ Ioo a.lo a.hi,
    HasDerivAt (D i) (-((i:ℝ)+1)*D (i+1) x) x

def atEdge (a : Range) (x : ℝ) := min a.hi (max a.lo x)

theorem on_edge (a : Range) (x : ℝ) : Admits a (atEdge a x) :=
  ⟨le_min a.valid (le_max_left _ _),min_le_left _ _⟩

theorem edge_id (hx : Admits a x) : atEdge a x=x := by
  rw [atEdge,max_eq_right hx.1,min_eq_right hx.2]

def continued (a : Range) (D : Jet) : ℕ → ℕ → ℝ → ℝ
  | 0, i, x => D i (atEdge a x)
  | m+1,i,x => D i a.lo + ∫ t in a.lo..x, -((i:ℝ)+1)*continued a D m (i+1) t

def extend (a : Range) (D : Jet) (N : ℕ) : Jet :=
  fun i => continued a D (N-1-i) i

variable (hs : Smooth a N D)
include hs
theorem cont_continued (k i : ℕ) (hi : i+k<N) : Continuous (continued a D k i) := by
  induction k generalizing i with
  | zero =>
    have h : Continuous (atEdge a) := continuous_const.min (continuous_const.max continuous_id)
    exact (hs.cont i hi).comp_continuous h (on_edge a)
  | succ k ih =>
    have h := (continuous_const (y:=-((i:ℝ)+1))).mul (ih (i+1) (by omega))
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((integral_hasStrictDerivAt_right (h.intervalIntegrable a.lo x)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt).const_add
      (D i a.lo)).hasDerivAt.continuousAt

theorem continue_eq (k i : ℕ) (hi : i+k<N) (hx : Admits a x) : continued a D k i x=D i x := by
  induction k generalizing i x with
  | zero => rw [continued,edge_id hx]
  | succ k ih =>
    have h := (continuous_const (y:=-((i:ℝ)+1))).mul (cont_continued hs k (i+1) (by omega))
    have h₀ : Icc a.lo x ⊆ Icc a.lo a.hi := Icc_subset_Icc_right hx.2
    have hd (y : ℝ) (hy : y ∈ Ioo a.lo x) :
        HasDerivAt (D i) (-((i:ℝ)+1)*continued a D k (i+1) y) y := by
      have hy' : y ∈ Ioo a.lo a.hi := ⟨hy.1,hy.2.trans_le hx.2⟩
      rw [ih _ (by omega) (Ioo_subset_Icc_self hy')]
      exact hs.der i (by omega) y hy'
    rw [continued,integral_eq_sub_of_hasDerivAt_of_le hx.1
      ((hs.cont i (by omega)).mono h₀) hd (h.intervalIntegrable _ _)]
    ring

theorem original (hn : 0<N) (hx : Admits a x) : extend a D N 0 x=D 0 x :=
  continue_eq hs _ _ (by omega) hx

theorem global (hi : k+1<N) (x : ℝ) :
    HasStrictDerivAt (extend a D N k) (-((k:ℝ)+1)*extend a D N (k+1) x) x := by
  have h := (continuous_const (y:=-((k:ℝ)+1))).mul
    (cont_continued hs (N-1-(k+1)) (k+1) (by omega))
  unfold extend
  rw [show N-1-k=N-1-(k+1)+1 by omega]
  exact (integral_hasStrictDerivAt_right (h.intervalIntegrable a.lo x)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).const_add _

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.on_edge
#print axioms Kasumi.Buried.Moment.edge_id
#print axioms Kasumi.Buried.Moment.cont_continued
#print axioms Kasumi.Buried.Moment.continue_eq
#print axioms Kasumi.Buried.Moment.original
#print axioms Kasumi.Buried.Moment.global
