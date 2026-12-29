import ImpactQuadraticData

/-! An oriented certificate determines both the endpoint and the unique limiting gradient. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}


theorem midpoint (h : Solved Z L H) : Strict Z ((L+H)/2) :=
  (h.interior _).mpr (by rw [mem_Ioo]; constructor <;> linarith [h.lt])

theorem boundary_iff (h : Solved Z L H) :
    Boundary Z u r ↔ Feasible Z u r ∧ (u = L ∨ u = H) := by
  rw [Boundary,h.interior,mem_Ioo]
  constructor
  · rintro ⟨hh,hx⟩
    have hb := (h.closed u).mp ⟨_,hh⟩
    exact ⟨hh, or_iff_not_imp_left.mpr fun hn =>
      hb.2.eq_or_lt.resolve_right (fun h' => hx ⟨lt_of_le_of_ne hb.1 (Ne.symm hn),h'⟩)⟩
  rintro ⟨hh,rfl | rfl⟩ <;> exact ⟨hh,by simp⟩

theorem endpoints (h : Solved Z L H) :
    (∃ r, Boundary Z L r) ∧ ∃ s, Boundary Z H s := by
  obtain ⟨q,hq⟩ := (h.closed L).mpr ⟨le_rfl,h.lt.le⟩
  obtain ⟨p,hp⟩ := (h.closed H).mpr ⟨h.lt.le,le_rfl⟩
  exact ⟨⟨q,(boundary_iff h).mpr ⟨hq,Or.inl rfl⟩⟩,
    p,(boundary_iff h).mpr ⟨hp,Or.inr rfl⟩⟩

theorem orient [Finite ι] (ht : 0 < t) (hz : Curvature t Z)
    (h : Solved Z L H) (hw : Stationary Z u r w) :
    (u = L ∧ 0 < mass Z w) ∨ (u = H ∧ mass Z w < 0) := by
  have hs := direction ht.le hz hw (midpoint h)
  have hd := (boundary_iff h).mp ((exact_test ht.le hz).mpr ⟨_,hw⟩)
  rcases hd.2 with rfl | rfl
  · left
    exact ⟨rfl,pos_of_mul_pos_left hs (by linarith [h.lt])⟩
  · right
    exact ⟨rfl,neg_of_mul_pos_left hs (by linarith [h.lt])⟩

theorem unique [Finite ι] (ht : 0 < t) (hz : Curvature t Z)
    (h : Solved Z L H) (hu : Boundary Z u r) (hs : Feasible Z u s) :
    s = r := by
  obtain ⟨w,hw⟩ := extract hu
  exact same_quote ht hz hw (left_ne_zero_of_mul (direction ht.le hz hw (midpoint h)).ne') hs

theorem certify [Finite ι] [Nonempty ι] {w z : Weights (Side ι)}
    (ht : 0 < t) (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A))
    (hl : Stationary (rows t τ σ A) L r w) (hh : Stationary (rows t τ σ A) H s z)
    (hl' : 0 < mass (rows t τ σ A) w) (hh' : mass (rows t τ σ A) z < 0) :
    Complete A t τ σ L H := by
  obtain ⟨a,b,h⟩ := solve_table ht ha hn
  obtain ⟨rfl,_⟩ := (orient ht (observations t τ σ A) h.solved hl).resolve_right
    (fun q => (not_lt.mpr hl'.le) q.2)
  obtain ⟨rfl,_⟩ := (orient ht (observations t τ σ A) h.solved hh).resolve_left
    (fun q => (not_lt.mpr hh'.le) q.2)
  exact h

theorem enumerate_exact [Fintype ι] (ht : 0 < t) (hz : Curvature t Z)
    (h : Solved Z L H) :
    ∃ r s, Boundary Z L r ∧ Boundary Z H s ∧ enumerate Z = {(L,r),(H,s)} := by
  obtain ⟨⟨r,hr⟩,s,hs⟩ := endpoints h
  refine ⟨r,s,hr,hs,?_⟩
  ext ⟨u,p⟩
  rw [search_iff ht hz (midpoint h),Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hp
    rcases ((boundary_iff h).mp hp).2 with rfl | rfl
    · exact Or.inl (Prod.ext rfl (unique ht hz h hr hp.1))
    · exact Or.inr (Prod.ext rfl (unique ht hz h hs hp.1))
  rintro (he|he)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hr
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hs

theorem exact_search [Fintype ι] [Nonempty ι]
    (ht : 0 < t) (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A)) :
    ∃ L H r s, Complete A t τ σ L H ∧ enumerate (rows t τ σ A) = {(L,r),(H,s)} ∧
      ∀ v p, Feasible (rows t τ σ A) v p →
        t/2 * normSq (p-r) ≤ v-L ∧ t/2 * normSq (p-s) ≤ H-v := by
  obtain ⟨a,b,h⟩ := solve_table ht ha hn
  have hz := observations t τ σ A
  obtain ⟨r,s,hr,hs,he⟩ := enumerate_exact ht hz h.solved
  refine ⟨a,b,r,s,h,he,?_⟩
  intro v p hp
  have hv := (h.solved.closed v).mp ⟨p,hp⟩
  obtain ⟨w,hw⟩ := extract hr
  obtain ⟨z,hh⟩ := extract hs
  have hmid := midpoint h.solved
  have hl := pinning ht.le hz hw (left_ne_zero_of_mul (direction ht.le hz hw hmid).ne') hp
  have hu := pinning ht.le hz hh (left_ne_zero_of_mul (direction ht.le hz hh hmid).ne') hp
  rw [abs_of_nonneg (sub_nonneg.mpr hv.1)] at hl
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv.2)] at hu
  exact ⟨hl,hu⟩

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.midpoint
#print axioms Kasumi.Impact.Envelope.Quadratic.boundary_iff
#print axioms Kasumi.Impact.Envelope.Quadratic.endpoints
#print axioms Kasumi.Impact.Envelope.Quadratic.orient
#print axioms Kasumi.Impact.Envelope.Quadratic.unique
#print axioms Kasumi.Impact.Envelope.Quadratic.certify
#print axioms Kasumi.Impact.Envelope.Quadratic.enumerate_exact
#print axioms Kasumi.Impact.Envelope.Quadratic.exact_search
