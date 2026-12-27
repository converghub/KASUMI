import BandPressure
import BandGaugeTest

/-! A row that sees both a direction and its image. Pulling the row
back from the observed space removes exactly one observable dimension. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
open Module FullKrylov
variable {F : W →ₗ[ℝ] V} {G : V →ₗ[ℝ] W} {j : W →ₗ[ℝ] ℝ} {f : V →ₗ[ℝ] ℝ}
variable {a u : W} {R : W →ₗ[ℝ] W}

theorem dual_point {x : V} (h : x≠0) : ∃ f : V →ₗ[ℝ] ℝ, f x≠0 := by
  obtain ⟨f,hf,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem
    (show x ∉ (⊥ : Submodule ℝ V) from h) inferInstance
  exact ⟨f,hf⟩

theorem dual_two {x y : V} (hx : x≠0) (hy : y≠0) :
    ∃ f : V →ₗ[ℝ] ℝ, f x≠0 ∧ f y≠0 := by
  obtain ⟨p,hp⟩ := dual_point hx
  obtain ⟨q,hq⟩ := dual_point hy
  by_cases h : p y=0
  · by_cases h' : q x=0
    · exact ⟨p+q,by simp [h',hp],by simp [h,hq]⟩
    exact ⟨q,h',hq⟩
  exact ⟨p,hp,h⟩

theorem visible_iff (hi : Function.Injective (pair F G)) (ha : pair F G u=a) :
    F a=0 ↔ F u=0 := by
  rw [←ha,swap]
  exact ⟨fun h => other_injective hi (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩

theorem visible_row (hi : Function.Injective (pair F G)) (ha : pair F G u=a)
    (hu : F u≠0) : ∃ f : V →ₗ[ℝ] ℝ, f (F u)≠0 ∧ f (F a)≠0 :=
  dual_two hu ((visible_iff hi ha).not.mpr hu)

theorem projected_range (ha : f (F a)≠0) :
    LinearMap.range (F.comp (project (f.comp F) a)) =
      (LinearMap.ker (f.domRestrict (LinearMap.range F))).map (LinearMap.range F).subtype := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,⟨project (f.comp F) a x,rfl⟩⟩,balanced (m:=f.comp F) ha x,rfl⟩
  rintro _ ⟨⟨_,⟨x,rfl⟩⟩,hx,rfl⟩
  exact ⟨x,by rw [LinearMap.comp_apply,unchanged (m:=f.comp F) (v:=x) hx]; rfl⟩

theorem observed_dimension [FiniteDimensional ℝ V] (ha : f (F a)≠0) :
    finrank ℝ (LinearMap.range (F.comp (project (f.comp F) a)))+1 =
      finrank ℝ (LinearMap.range F) := by
  have hf : f.domRestrict (LinearMap.range F)≠0 := by
    intro h
    apply ha
    exact DFunLike.congr_fun h ⟨F a,⟨a,rfl⟩⟩
  rw [projected_range ha,Submodule.finrank_map_subtype_eq,Dual.finrank_ker_add_one_of_ne_zero hf]

theorem section_dimension [FiniteDimensional ℝ W] (ha : j a≠0) :
    finrank ℝ (LinearMap.ker j)+1 = finrank ℝ W := by
  have h : j≠0 := by intro hj; exact ha (DFunLike.congr_fun hj a)
  exact Dual.finrank_ker_add_one_of_ne_zero h

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.dual_point
#print axioms Kasumi.BandPivot.dual_two
#print axioms Kasumi.BandPivot.visible_iff
#print axioms Kasumi.BandPivot.visible_row
#print axioms Kasumi.BandPivot.projected_range
#print axioms Kasumi.BandPivot.observed_dimension
#print axioms Kasumi.BandPivot.section_dimension
