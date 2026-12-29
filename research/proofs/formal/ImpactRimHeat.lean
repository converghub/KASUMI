import ImpactRimRates
import ImpactRailPositive

/-! All five heat integrals are invariant under the pressure offset
and the extra liquid-gas cut. The caloric reading and the reversible work
are accounted for separately on the new mesh. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) (x : X) (y : Vec)

variable (φ : Scalar)

theorem component_eq (V : Flow.State Bool → Scalar)
    (hl : ∀ k z, V (liquid r f c k) z = V (air r k f) z) :
    Flow.component (mesh r f c) V φ = Flow.component (Rail.mesh r f) V φ := by
  have hv : bulk (mesh r f c) V = bulk (Rail.mesh r f) V := by
    funext z
    simp only [bulk,mesh,stack,lower,Rail.mesh,Rail.stack,select]
    split_ifs <;> first | rfl | exact hl _ _
  rw [Flow.component,hv]
  rfl

theorem stack_eq (h : Flow.Rates → ℝ) (hz : ∀ z, h (cap c z) = 0) :
    surface (stack r f c j) (surfaceRate r f c h) φ =
      surface (Rail.stack r f j) (Rail.surfaceRate r f h) φ := by
  have he : surfaceRate r f c h ∘ arcFace r f c j = 0 := by
    funext z
    simp [surfaceRate,arc_load,hz]
  have hf : surfaceRate r f c h ∘ freeFace r f c j =
      Rail.surfaceRate r f h ∘ Rail.freeFace r f j := by
    funext z
    simp [surfaceRate,free_load,Rail.surfaceRate,Rail.free_load]
  have hs : surfaceRate r f c h ∘ slipFace r j =
      Rail.surfaceRate r f h ∘ slipFace r j := by
    funext z
    simp [surfaceRate,slip_load,Rail.surfaceRate,Rail.slip_load]
  simp only [arcFace,freeFace,Rail.freeFace,Rail.slipFace] at he hf hs
  simp only [stack,lower,Rail.stack,top,surface_split,surface_leaf,zero_add,he,hs]
  unfold top lower at hf
  rw [hf]
  simp [area]

theorem surface_eq (h : Flow.Rates → ℝ) (hz : ∀ z, h (cap c z) = 0)
    (hw : ∀ z, h (Offset.waveRate (gap c) f r.p r.D z) = h (Curved.waveRate f r.p r.D z)) :
    surface (mesh r f c) (surfaceRate r f c h) φ =
      surface (Rail.mesh r f) (Rail.surfaceRate r f h) φ := by
  have hf : surfaceRate r f c h ∘ longitudinalFace r f c =
      Rail.surfaceRate r f h ∘ Rail.longitudinalFace r f := by
    funext z
    simp only [Function.comp_apply,surfaceRate,front_load,Rail.surfaceRate,Rail.front_load,wave]
    split
    · rename_i he
      simp only [hw,Rail.wave,if_pos (below c _ he).le]
    rfl
  unfold longitudinalFace Rail.longitudinalFace at hf
  rw [mesh,Rail.mesh,surface_split,surface_split,stack_eq _ _ _ _ _ h hz,
    stack_eq _ _ _ _ _ h hz,hf]

theorem heats_eq : heats r f c φ = Rail.heats r f φ := by
  have hl (b k : Bool) (z : X) :
      loss (liquid r f c k) b z = loss (air r k f) b z := by
    rw [liquid,Offset.loss_zero,(Rail.air_rates r f k z).2.1 b]
    rfl
  funext l
  fin_cases l
  · exact surface_eq r f c φ Flow.Rates.shock (fun _ => mul_zero _) (fun _ => rfl)
  · refine component_eq r f c φ drag (fun k z => ?_)
    rw [liquid,Offset.drag_zero,(Rail.air_rates r f k z).1]
    rfl
  · exact component_eq r f c φ Flow.fluid (hl false)
  · exact component_eq r f c φ Flow.solid (hl true)
  exact surface_eq r f c φ Flow.Rates.slip (fun _ => mul_zero _) (fun _ => rfl)

variable {r f φ}

theorem positive (h : Rail.Sees r φ) (l : Fin 5) : 0 < heats r f c φ l := by
  rw [heats_eq]
  exact Rail.positive h l

theorem intersection (hp : Test φ) (hn : 0 ≤ φ) (hs : Function.support φ ⊆ domain r c)
    (t z : ℝ) (ht : 0 < φ (Rail.junction r t z)) :
    reading r f c φ - work r f c φ = ∑ l, heats r f c φ l ∧
      (∀ l, 0 < heats r f c φ l) ∧ work r f c φ < reading r f c φ := by
  have h := (Rail.intersection (f := f) hp hn (hs.trans inter_subset_left) t z ht).2.1
  rw [←heats_eq r f c φ] at h
  refine ⟨five r f c hp hs,h,sub_pos.mp ?_⟩
  rw [five r f c hp hs]
  exact Finset.sum_pos (fun l _ => h l) Finset.univ_nonempty

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.component_eq
#print axioms Kasumi.Impact.Atlas.Rim.stack_eq
#print axioms Kasumi.Impact.Atlas.Rim.surface_eq
#print axioms Kasumi.Impact.Atlas.Rim.heats_eq
#print axioms Kasumi.Impact.Atlas.Rim.positive
#print axioms Kasumi.Impact.Atlas.Rim.intersection
