import MomentPeano

/-! Removing either endpoint leaves exactly N interpolation knots, even when some pressures occur twice. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem revert_loc (x : ℝ) : loc (loc x)=x := by unfold loc; ring

theorem loc_injective : Function.Injective loc := Function.LeftInverse.injective revert_loc

def knotSet (a : Range) (N : ℕ) (r : ℝ) :=
  ((cover a (innerNodes a N)).erase (loc r)).image loc

theorem knot_data (ha : a.lo<a.hi) (hn : 2≤N) (hr : x=a.lo ∨ x=a.hi) :
    (knotSet a N x).card=N ∧
    (∀ z ∈ knotSet a N x, Admits a z) ∧
    ∀ p∈(ringTrain a N 0).points++(ringTrain a N Real.pi).points, p≠x → p∈knotSet a N x := by
  have ht := ring_tight ha hn
  have hm : loc x ∈ cover a (innerNodes a N) := by
    rcases hr with rfl|rfl
    · exact ht.right
    exact ht.left
  refine ⟨?_,?_,?_⟩
  · rw [knotSet,Finset.card_image_of_injective _ loc_injective]
    have hu := (distinct ht).1
    have hc := Finset.card_erase_add_one hm
    omega
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := ht.containsAll _ (Finset.mem_erase.mp hq).2
    unfold loc at h₁ h₂ ⊢
    exact ⟨by linarith only [h₂],by linarith only [h₁]⟩
  intro p hp h
  exact Finset.mem_image.mpr ⟨loc p, Finset.mem_erase.mpr
    ⟨loc_injective.ne h,(List.mem_append.mp hp).elim (ht.over p) (ht.under p)⟩,revert_loc p⟩

theorem samples (f : ℝ → ℝ) {U : Finset ℝ} (hU : U.card=N) (hn : 0<N) :
    ∃ p : ℝ[X], p.natDegree<N ∧ ∀ z∈U, f z=p.eval z := by
  let p := Lagrange.interpolate U id f
  have hi := Set.injOn_id (↑U : Set ℝ)
  refine ⟨p,?_, fun _ hx => (Lagrange.eval_interpolate_at_node f hi hx).symm⟩
  by_cases h : p=0
  · simpa only [h,natDegree_zero] using hn
  rw [natDegree_lt_iff_degree_lt h,←hU]
  exact Lagrange.degree_interpolate_lt f hi

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.revert_loc
#print axioms Kasumi.Buried.Moment.loc_injective
#print axioms Kasumi.Buried.Moment.knot_data
#print axioms Kasumi.Buried.Moment.samples
