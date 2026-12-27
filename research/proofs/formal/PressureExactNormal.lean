import PressureExactRigidity

/-! For a compatible symmetric linear system, CG on the squared operator solves the original equation in at most the ambient dimension. The unsquared system may be singular and indefinite. -/
noncomputable section
namespace Kasumi.PressureExact
open Module PressureWork ExactCG
variable {I : Type*} [Fintype I]
  (T : Vec I →ₗ[ℝ] Vec I) (hs : symmetricMap T)

def normalSolve (b : Vec I) := solve (dot I) (T.comp T) (T b) 0 (Fintype.card I)

include hs

theorem range_inj (v : Vec I) (hv : v ∈ LinearMap.range T) (he : T v=0) :
    v=0 := by
  by_contra hn
  obtain ⟨x,rfl⟩ := hv
  have h := hs (T x) x
  rw [he,map_zero] at h
  exact (dot_pos _ hn).ne' h

theorem normal_symmetric (x y : Vec I) :
    dot I x (T (T y))=dot I y (T (T x)) := by
  rw [hs x,hs y,dot_comm]

theorem normal_strict (x : Vec I) (hx : x ∈ LinearMap.range T) (hn : x ≠ 0) :
    0 < dot I x (T (T x)) := by
  rw [hs x]
  exact dot_pos _ (mt (range_inj T hs x hx) hn)

theorem normal_correct (b : Vec I) :
    T (T (normalSolve T b))=T b := by
  let K := LinearMap.range T
  let L := T.comp T
  have st : ∀ a ∈ K, L a ∈ K := fun a _ => LinearMap.mem_range_self T (T a)
  have mem : T b-L 0 ∈ K := by
    rw [map_zero,sub_zero]
    exact LinearMap.mem_range_self ..
  have ht (u v : K) :
      induced K u (L.restrict st v) = induced K v (L.restrict st u) :=
    normal_symmetric T hs u v
  have hp (u : K) (hu : u ≠ 0) :
      0 < induced K u (L.restrict st u) :=
    normal_strict T hs _ u.property (fun h => hu (Subtype.ext h))
  have hn : finrank ℝ K ≤ Fintype.card I := by simpa only [finrank_pi] using K.finrank_le
  have hh := ExactCG.exact (induced K) (L.restrict st) (⟨T b-L 0,mem⟩ : K) 0 ⊤ (induced_symm K)
    (induced_pos K) ht hp (fun _ _ => Submodule.mem_top)
    Submodule.mem_top (Fintype.card I) (by rw [finrank_top]; exact hn)
  change L (solve (dot I) L (T b) 0 (Fintype.card I))=T b
  rw [lift_solve _ _ st _ _ mem,map_add]
  exact (congrArg (L 0 + ·) (congrArg Subtype.val hh)).trans (add_sub_cancel _ _)

theorem normal_exact (b : Vec I) (hb : b ∈ LinearMap.range T) :
    T (normalSolve T b)=b := by
  apply sub_eq_zero.mp
  apply range_inj T hs _ ((LinearMap.range T).sub_mem (LinearMap.mem_range_self ..) hb)
  rw [map_sub,normal_correct T hs,sub_self]

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.range_inj
#print axioms Kasumi.PressureExact.normal_symmetric
#print axioms Kasumi.PressureExact.normal_strict
#print axioms Kasumi.PressureExact.normal_correct
#print axioms Kasumi.PressureExact.normal_exact
