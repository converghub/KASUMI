import ImpactAppMaterialTrace
import ImpactAppMaterialReport

/-! The explicit weight and either displayed upper endpoint lead to complete material laws, with uniform mixed lower bounds for both interpretations of the exported number. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.AppMaterial
open Coupled MeasureTheory Set PhaseAffine Control

open Stability

variable {z : Inputs} {p : Output}

def Supported (r : Rig) (w m : ℝ) : Prop :=
  0 < m ∧ Window.Complete r (Reinforced.material r w) w ∧
  ∀ (v : Models r) (x : X) (hx : x ∈ domain r.d), 1 ≤ x 2 → ∀ j i a b u,
    m * (dot a a * dot b b + u^2) ≤
      Window.rankTest r (Reinforced.material r w) v j i x hx.2.2 a b u

theorem supported (h : Legal z) (w m : ℝ)
    (hw : ((design z).1:ℝ) ≤ w) (hm : 0 < m) (hi : m ≤ (joint z:ℝ)) :
    Supported (rig h) w m := by
  rw [(design_spec h).1] at hw
  rw [(design_spec h).2.2] at hi
  refine ⟨hm,complete h hw,?_⟩
  intro v x hx hy j i a b u
  have nn (v : Vec) : 0 ≤ dot v v := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  exact (mul_le_mul_of_nonneg_right hi (add_nonneg (mul_nonneg (nn _) (nn _)) (sq_nonneg u))).trans
    (Window.mixed (Window.direct hw) hx hy v j i a b u)

theorem rounded (h : Legal z) (hp : check z p = true) :
    Supported (rig h) (design z).1 (joint z) ∧
    Supported (rig h) p.certifiedWeight.highDecimal p.certifiedMixedMargin.lowDecimal ∧
    Supported (rig h) p.certifiedWeight.highBinary p.certifiedMixedMargin.lowBinary := by
  obtain ⟨hd,hb,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := design_range h hp
  rw [←(design_spec h).1] at hd hb
  rw [←(design_spec h).2.2] at h₂ h₄
  exact ⟨supported h _ _ le_rfl (by exact_mod_cast (positive h).2.2) le_rfl,
    supported h _ _ hd h₁ h₂,supported h _ _ hb h₃ h₄⟩

theorem sharp_interval (h : Legal z) :
    let r := rig h
    let f := vortex h
    let c := vessel h.2.2.2
    let ws := tracking r c z.length
    let S := Reinforced.material r (design z).1
    Window.Unchanged r f c S ws 0 z.duration ∧
      ∃ v : Models r, Stability.heat v = (z.fraction:ℝ) * cap r ∧
        Persistent r f c v ∧ Window.Valid r f c S (design z).1 v := by
  intro r f c ws S
  have hw : Reinforced.weight r ≤ ((design z).1:ℝ) := (design_spec h).1.ge
  have hs := complete h hw
  obtain ⟨hp,hf⟩ := h.2.2.2.2.2.2.2.2
  have hq : (z.fraction:ℝ) * cap r ∈ Ioo (0:ℝ) (cap r) :=
    ⟨mul_pos (by exact_mod_cast hp) (cap_pos _),
      mul_lt_of_lt_one_left (cap_pos _) (by exact_mod_cast hf)⟩
  obtain ⟨v,hv,_,hl⟩ := (hs.2.1 _).mpr hq
  exact ⟨hs.2.2 _ _ _ _ _ (moving_sample h),v,hv,persists f c v,hl f c⟩

theorem accepted (h : Legal z) (hp : check z p = true) (ha : p.within = true) :
    let r := rig h
    let S := Reinforced.material r (coefficient z)
    ∀ v : Models r, ∀ x : X, 0 < x 0 → x 0 < (z.duration:ℝ) → 1 ≤ x 2 →
      ∀ (hy : x 2 < 2) j i a b u, (a ≠ 0 ∧ b ≠ 0) ∨ u ≠ 0 →
      0 < Window.rankTest r S v j i x hy a b u := by
  intro r S v x ht hu hl hy j i a b u hn
  have he : (z.duration:ℝ) ≤ (durationBound z:ℝ) := by
    exact_mod_cast (reached h).mpr ((time_range h hp).1.mp ha)
  exact positive_test h v j i x ht (hu.trans_le he) hl hy a b u hn

end Kasumi.Impact.Atlas.Rail.AppMaterial
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.supported
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.rounded
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.sharp_interval
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.accepted
