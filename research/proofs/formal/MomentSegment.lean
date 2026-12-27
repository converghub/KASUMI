import MomentContinuation

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def Bent (a : Range) (g : ℝ → ℝ) :=
  ∀ x y z, a.lo≤x → x<y → y<z → z≤a.hi →
    (z-x)*g y ≤ (z-y)*g x+(y-x)*g z

structure Profile (a : Range) (N : ℕ) (D : Jet)  : Prop extends Smooth a N D where
  anti : AntitoneOn (D (N-1)) (Icc a.lo a.hi)
  bent : Bent a (D (N-1))

def FiniteSlope (a : Range) (g : ℝ → ℝ) :=
  ∃ M : ℝ, 0≤M ∧ ∀ x y : ℝ, a.lo≤x → x<y → y≤a.hi → g x-g y ≤ M*(y-x)

theorem edge_mono (a : Range) : Monotone (atEdge a) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

theorem top_ext (a : Range) (N : ℕ) (D : Jet) (x : ℝ) :
    extend a D N (N-1) x=D (N-1) (atEdge a x) := by
  rw [extend,Nat.sub_self,continued]

theorem bent_edge {g : ℝ → ℝ} (ha : AntitoneOn g (Icc a.lo a.hi)) (hg : Bent a g)
    (hl : a.lo<x) (h : x<y) (k : y<z) :
    (z-x)*g (atEdge a y) ≤ (z-y)*g (atEdge a x)+(y-x)*g (atEdge a z) := by
  have hx : a.lo≤x := hl.le
  have hy := (hl.trans h).le
  have hz := (hl.trans (h.trans k)).le
  rcases le_or_gt a.hi y with he|he
  · have hv := ha (on_edge a x) (on_edge a y) (edge_mono a h.le)
    have hw : atEdge a y = atEdge a z := by
      rw [atEdge,atEdge,max_eq_right hy,max_eq_right hz,min_eq_left he,min_eq_left (he.trans k.le)]
    rw [←hw]
    linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr k.le)]
  rw [edge_id (x:=x) ⟨hx,(h.trans he).le⟩,edge_id (x:=y) ⟨hy,he.le⟩]
  have h₁ : y < atEdge a z := lt_min he (k.trans_le (le_max_right ..))
  have ht := hg x y (atEdge a z) hx h h₁ (on_edge a z).2
  have hv := ha (show Admits a x from ⟨hx,(h.trans he).le⟩)
    (show Admits a y from ⟨hy,he.le⟩) h.le
  have hu : atEdge a z ≤ z := by rw [atEdge,max_eq_right hz]; exact min_le_right _ _
  linarith only [ht,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hu)]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.edge_mono
#print axioms Kasumi.Buried.Moment.top_ext
#print axioms Kasumi.Buried.Moment.bent_edge
