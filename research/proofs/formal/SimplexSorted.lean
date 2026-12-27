import SimplexMultiplicity

/-! Canonical multiset representatives for integer control nets. Sorting
acts on a tuple of arbitrary length. The vertex alphabet need not have
the same size as the tuple. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d p : ℕ}

abbrev Row (d p : ℕ) := Fin p → Side (Fin d)

def sortedWord (w : Row d p) := Classical.choose (ordered_representative w)
def sortedRows (d p : ℕ) := univ.image (sortedWord (d := d) (p := p))
def faceRows (f : Side (Fin d)) (p : ℕ) :=
  (sortedRows d p).filter (fun w => ∀ i, w i ≠ f)
def RowSymmetric (h : Row d p → ℤ) :=
  ∀ v w, v ∈ orbitWords w → h v = h w

theorem label_injective : Function.Injective (label (d := d)) := by
  rintro (a|a) (b|b) h
  · rfl
  · simp only [label] at h; omega
  · simp only [label] at h; omega
  · simp only [label] at h
    exact congrArg some (Fin.ext (by omega))

theorem unique_ordered {v w : Row d p} (hv : Ordered v) (hw : Ordered w)
    (h : v ∈ orbitWords w) : v = w := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp h
  have he : (label ∘ w) ∘ σ = label ∘ w := List.ofFn_injective
    (List.eq_of_perm_of_sorted (σ.ofFn_comp_perm (label ∘ w)) hv.ofFn_sorted hw.ofFn_sorted)
  exact funext fun i => label_injective (congrFun he i)

theorem sorted_spec (w : Row d p) :
    sortedWord w ∈ orbitWords w ∧ Ordered (sortedWord w) :=
  Classical.choose_spec (ordered_representative w)

theorem sorted_invariant {v w : Row d p} (h : v ∈ orbitWords w) :
    sortedWord v = sortedWord w := by
  apply unique_ordered (sorted_spec v).2 (sorted_spec w).2
  rw [orbit_same (sorted_spec w).1,← orbit_same h]
  exact (sorted_spec v).1

theorem mem_sorted (w : Row d p) : w ∈ sortedRows d p ↔ Ordered w := by
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact (sorted_spec v).2
  · intro h
    exact mem_image.mpr ⟨w,mem_univ _,unique_ordered (sorted_spec w).2 h (sorted_spec w).1⟩

theorem sorted_fiber {w : Row d p} (h : w ∈ sortedRows d p) :
    (univ.filter (fun v => sortedWord v = w)) = orbitWords w := by
  have he := unique_ordered (sorted_spec w).2 ((mem_sorted w).mp h) (sorted_spec w).1
  ext v
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun hv => hv ▸ orbit_reverse (sorted_spec v).1,
    fun hv => (sorted_invariant hv).trans he⟩

theorem sum_sorted {B : Type} [AddCommMonoid B] (h : Row d p → B) :
    ∑ v, h v = ∑ w ∈ sortedRows d p, ∑ v ∈ orbitWords w, h v := by
  have hs : ∀ v ∈ (univ : Finset (Row d p)), sortedWord v ∈ sortedRows d p :=
    fun v hv => mem_image_of_mem sortedWord hv
  rw [← sum_fiberwise_of_maps_to hs h]
  exact sum_congr rfl fun w hw => by rw [sorted_fiber hw]

theorem mem_face_rows (f : Side (Fin d)) (w : Row d p) :
    w ∈ faceRows f p ↔ Ordered w ∧ ∀ i, w i ≠ f := by
  rw [faceRows,mem_filter,mem_sorted]

theorem ordered_count {v w : Row d p} (h : v ∈ orbitWords w) :
    labelCount v = labelCount w := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp h
  funext f
  refine card_bij' (fun i _ => σ i) (fun i _ => σ.symm i) ?_ ?_ ?_ ?_
  · exact fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [rearrange,Equiv.apply_symm_apply]
    exact (mem_filter.mp hi).2
  · exact fun i _ => Equiv.symm_apply_apply _ i
  · exact fun i _ => Equiv.apply_symm_apply _ i

end Kasumi.Simplex

#print axioms Kasumi.Simplex.label_injective
#print axioms Kasumi.Simplex.unique_ordered
#print axioms Kasumi.Simplex.sorted_spec
#print axioms Kasumi.Simplex.sorted_invariant
#print axioms Kasumi.Simplex.mem_sorted
#print axioms Kasumi.Simplex.sorted_fiber
#print axioms Kasumi.Simplex.sum_sorted
#print axioms Kasumi.Simplex.mem_face_rows
#print axioms Kasumi.Simplex.ordered_count
