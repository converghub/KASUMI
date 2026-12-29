import Mathlib.Analysis.Convex.Radon
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas

/-! Compactness is applied to fitted values in the product topology.
The coefficients need not be bounded. -/
noncomputable section
namespace Kasumi.Thermal.Free
open Finset

variable {X E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem fit_product (L : E →ₗ[ℝ] (X → ℝ)) (K : X → Set ℝ)
    (hk : ∀ x, IsCompact (K x)) (hk' : ∀ x, (K x).Nonempty)
    (h : ∀ s : Finset X, ∃ c, ∀ x ∈ s, L c x ∈ K x) :
    ∃ c, ∀ x, L c x ∈ K x := by
  classical
  let P (s : Finset X) : E →ₗ[ℝ] (s → ℝ) :=
    LinearMap.pi (fun i => (LinearMap.proj i.val).comp L)
  let C (s : Finset X) : Set (X → ℝ) :=
    (fun (y : X → ℝ) (i : s) => y i.val) ⁻¹' (LinearMap.range (P s) : Set (s → ℝ))
  have hc (s) : IsClosed (C s) :=
    (LinearMap.range (P s)).closed_of_finiteDimensional.preimage
      (continuous_pi fun i => continuous_apply i.val)
  choose w hw using hk'
  have aux (u : Finset (Finset X)) :
      (Set.univ.pi K ∩ ⋂ s ∈ u, C s).Nonempty := by
    let v := u.biUnion id
    obtain ⟨c,hc'⟩ := h v
    let z := fun x => if x ∈ v then L c x else w x
    refine ⟨z,Set.mem_univ_pi.mpr (fun x => ?_),Set.mem_iInter₂.mpr fun s hs => ?_⟩
    · unfold z
      split
      · exact hc' x ‹_›
      · exact hw x
    refine ⟨c,funext fun i => ?_⟩
    have hi : i.val ∈ v := mem_biUnion.mpr ⟨s,hs,i.property⟩
    exact (if_pos hi : z i.val = L c i.val).symm
  obtain ⟨z,hz,he⟩ := (isCompact_univ_pi hk).inter_iInter_nonempty C hc aux
  have hz' : z ∈ LinearMap.range L := by
    by_contra hn
    obtain ⟨s,V,hV,hu⟩ :=
      isOpen_pi_iff.mp (LinearMap.range L).closed_of_finiteDimensional.isOpen_compl z hn
    obtain ⟨c,hc'⟩ := Set.mem_iInter.mp he s
    refine hu (a:=L c) ?_ (show L c ∈ LinearMap.range L from ⟨c,rfl⟩)
    intro x hx
    have hh : L c x = z x := congrFun hc' ⟨x,hx⟩
    exact hh.symm ▸ (hV x hx).2
  obtain ⟨c,rfl⟩ := hz'
  exact ⟨c,Set.mem_univ_pi.mp hz⟩

/-- Variable dimension Helly test for an arbitrary, possibly infinite family of slabs. -/
theorem strips (L : E →ₗ[ℝ] (X → ℝ)) (f : X → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s : Finset X, s.card ≤ Module.finrank ℝ E + 1 →
      ∃ c, ∀ x ∈ s, |f x - L c x| ≤ r) :
    ∃ c, ∀ x, |f x - L c x| ≤ r := by
  let K := fun x => Set.Icc (f x-r) (f x+r)
  let C := fun x => ((LinearMap.proj x).comp L) ⁻¹' K x
  have he (x c) : c ∈ C x ↔ |f x - L c x| ≤ r := by
    change f x-r ≤ L c x ∧ L c x ≤ f x+r ↔ _
    rw [abs_le]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  have cv (x) : Convex ℝ (C x) :=
    (convex_Icc _ _).linear_preimage ((LinearMap.proj x).comp L)
  have aux (s : Finset X) : ∃ c, ∀ x ∈ s, L c x ∈ K x := by
    obtain ⟨c,hc⟩ := Convex.helly_theorem' (s:=s) (F:=C) (fun x _ => cv x)
      (fun u _ hu => by
        obtain ⟨d,hd⟩ := h u hu
        exact ⟨d,Set.mem_iInter₂.mpr fun x hx => (he x d).mpr (hd x hx)⟩)
    exact ⟨c,Set.mem_iInter₂.mp hc⟩
  obtain ⟨c,hc⟩ := fit_product L K (fun _ => isCompact_Icc)
    (fun x => ⟨f x,sub_le_self _ hr,le_add_of_nonneg_right hr⟩) aux
  exact ⟨c,fun x => (he x c).mp (hc x)⟩

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.fit_product
#print axioms Kasumi.Thermal.Free.strips
