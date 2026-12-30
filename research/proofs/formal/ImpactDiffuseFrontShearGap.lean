import ImpactDiffuseFrontShearPlateau
import ImpactDiffuseFrontShearCampaign

/-!
A finite campaign touches a finite list of volume coordinates through either launches or
inspections. Inside any incident Mach interval there is a nontrivial closed interval avoiding
every one of these slices.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

variable {w : Medium} (T : Campaign w)

def columns :=
  ((trials T).map (fun R => R.regime.r⁻¹) ++ (sites T).map (fun p => p 0)).toFinset

def unobstructed : Set ℝ := {M | (ratio M)⁻¹ ∉ columns T}

def freeRegion : Set Plane := {p | p 0 ∉ columns T}

theorem free_open : IsOpen (freeRegion T) := by
  have hc : Continuous (fun p : Plane => p 0) := (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous
  exact (columns T).finite_toSet.isClosed.isOpen_compl.preimage hc

theorem avoiding (K : Set ℝ) (hk : K ⊆ unobstructed T) : closedStrip w K ⊆ freeRegion T := by
  rintro _ ⟨v,hv,rfl⟩
  exact hk hv.1

theorem protect_inspection (p : Plane) (hp : p ∈ sites T) : p ∉ freeRegion T := by
  apply not_not.mpr
  rw [columns,List.mem_toFinset,List.mem_append]
  exact .inr (List.mem_map.mpr ⟨p,hp,rfl⟩)

theorem protect_launch (R : Trial w) (hr : R ∈ trials T) (p : Plane) (hp : p 0 = R.regime.r⁻¹) :
    p ∉ freeRegion T := by
  apply not_not.mpr
  rw [columns,List.mem_toFinset,List.mem_append]
  exact .inl (List.mem_map.mpr ⟨R,hr,hp.symm⟩)

theorem open_interval (l r : ℝ) (h : l < r) :
    ∃ a b, l < a ∧ a < b ∧ b < r ∧ Icc a b ⊆ unobstructed T := by
  have hf : ((unobstructed T)ᶜ).Finite := by
    apply ((columns T).finite_toSet.preimage ratio_injective.injOn).subset
    exact fun _ h => not_not.mp h
  obtain ⟨u,hu,hn⟩ := (Ioo_infinite h).exists_not_mem_finite hf
  have ho : IsOpen (unobstructed T) := isClosed_compl_iff.mp hf.isClosed
  have ht := (isOpen_Ioo.inter ho).mem_nhds
    (show u ∈ Ioo l r ∩ unobstructed T from ⟨hu,not_not.mp hn⟩)
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨x,hax,hxu⟩ := exists_between hab.1
  obtain ⟨y,huy,hyb⟩ := exists_between hab.2
  have hxy := hxu.trans huy
  refine ⟨x,y,(hs ⟨hax,hxy.trans hyb⟩).1.1,hxy,(hs ⟨hax.trans hxy,hyb⟩).1.2,?_⟩
  exact fun _ hz => (hs ⟨hax.trans_le hz.1,hz.2.trans_lt hyb⟩).2

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.free_open
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.avoiding
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.protect_inspection
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.protect_launch
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.open_interval
