import ImpactAppMaterialExposure

/-! The printed enclosure is read as either its decimal or its binary64 value. Both pairs of endpoints must bracket the same positive rational. The time comparison uses the exact rational values. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.AppMaterial
open Coupled MeasureTheory Set PhaseAffine Control

structure Entry where
  exact : ℚ
  lowDecimal : ℚ
  lowBinary : ℚ
  highDecimal : ℚ
  highBinary : ℚ

def guards (p : Entry) (q : ℚ) :=
  decide (p.exact = q ∧ 0 < p.lowDecimal ∧ 0 < p.lowBinary ∧
    p.lowDecimal ≤ q ∧ p.lowBinary ≤ q ∧ q ≤ p.highDecimal ∧ q ≤ p.highBinary)

theorem lower (p : Entry) (q : ℚ) (h : guards p q = true) :
    (0 < (p.lowDecimal:ℝ) ∧ (p.lowDecimal:ℝ) ≤ q) ∧
    (0 < (p.lowBinary:ℝ) ∧ (p.lowBinary:ℝ) ≤ q) := by
  obtain ⟨_,hd,hb,hd',hb',_⟩ := of_decide_eq_true h
  exact_mod_cast show (0 < p.lowDecimal ∧ p.lowDecimal ≤ q) ∧
    (0 < p.lowBinary ∧ p.lowBinary ≤ q) from ⟨⟨hd,hd'⟩,⟨hb,hb'⟩⟩

theorem upper (p : Entry) (q : ℚ) (h : guards p q = true) :
    (q:ℝ) ≤ p.highDecimal ∧ (q:ℝ) ≤ p.highBinary := by
  obtain ⟨_,_,_,_,_,hd,hb⟩ := of_decide_eq_true h
  exact_mod_cast show q ≤ p.highDecimal ∧ q ≤ p.highBinary from ⟨hd,hb⟩

structure Output where
  unitHorizon : Entry
  viscousLimit : Entry
  horizon : Entry
  weight : Entry
  transverseStiffness : Entry
  certifiedWeight : Entry
  certifiedMargin : Entry
  certifiedMixedMargin : Entry
  exposure : Entry
  within : Bool

variable (z : Inputs) (p : Output)

def recordedExposure (z : Inputs) := 2 * z.duration * z.radius

def check :=
  guards p.unitHorizon (originalTime z) &&
  guards p.viscousLimit (limit z) &&
  guards p.horizon (durationBound z) &&
  guards p.weight (coefficient z) &&
  guards p.transverseStiffness (transverse z) &&
  guards p.certifiedWeight (design z).1 &&
  guards p.certifiedMargin (design z).2 &&
  guards p.certifiedMixedMargin (joint z) &&
  guards p.exposure (recordedExposure z) &&
  decide (p.within = decide (z.duration ≤ durationBound z))

theorem check_iff :
    check z p = true ↔
      guards p.unitHorizon (originalTime z) = true ∧
      guards p.viscousLimit (limit z) = true ∧
      guards p.horizon (durationBound z) = true ∧
      guards p.weight (coefficient z) = true ∧
      guards p.transverseStiffness (transverse z) = true ∧
      guards p.certifiedWeight (design z).1 = true ∧
      guards p.certifiedMargin (design z).2 = true ∧
      guards p.certifiedMixedMargin (joint z) = true ∧
      guards p.exposure (recordedExposure z) = true ∧
      p.within = decide (z.duration ≤ durationBound z) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

variable {z p}

theorem design_range (h : Legal z) (hp : check z p = true) :
    Reinforced.weight (rig h) ≤ (p.certifiedWeight.highDecimal:ℝ) ∧
    Reinforced.weight (rig h) ≤ (p.certifiedWeight.highBinary:ℝ) ∧
    (0 < (p.certifiedMixedMargin.lowDecimal:ℝ) ∧
      (p.certifiedMixedMargin.lowDecimal:ℝ) ≤ Reinforced.mixedMargin (rig h)) ∧
    (0 < (p.certifiedMixedMargin.lowBinary:ℝ) ∧
      (p.certifiedMixedMargin.lowBinary:ℝ) ≤ Reinforced.mixedMargin (rig h)) := by
  obtain ⟨_,_,_,_,_,hw,_,hm,_⟩ := (check_iff _ _).mp hp
  obtain ⟨hd,hb⟩ := upper _ _ hw
  have hl := lower _ _ hm
  rw [← (design_spec h).1,← (design_spec h).2.2]
  exact ⟨hd,hb,hl⟩

theorem time_range (h : Legal z) (hp : check z p = true) :
    (p.within = true ↔
      (z.duration:ℝ) ≤ if z.certified then Reinforced.window (rig h) else horizon (rig h)) ∧
    (z.certified = true → p.within = true) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,he⟩ := (check_iff _ _).mp hp
  rw [he,decide_eq_true_eq]
  refine ⟨reached h,?_⟩
  intro hc
  rw [durationBound,if_pos hc]
  exact h.2.2.2.2.2.2.2.1

theorem record_exposure (h : Legal z) (hp : check z p = true) :
    let r := rig h
    let c := vessel h.2.2.2
    let ws := tracking r c z.length
    (p.exposure.exact:ℝ) = Stability.exposure r (Control.unit (slab 0 z.duration ws)) ∧
    (p.exposure.exact:ℝ) = 2*(z.duration:ℝ)*z.radius := by
  intro r c ws
  obtain ⟨_,_,_,_,_,_,_,_,hg,_⟩ := (check_iff _ _).mp hp
  have he : p.exposure.exact = recordedExposure z := (of_decide_eq_true hg).1
  have ht : 0 < (z.duration:ℝ) := by exact_mod_cast h.2.2.2.2.2.2.1
  have hl : 0 < (z.length:ℝ) := by exact_mod_cast h.2.2.2.2.2.1
  dsimp only [ws]
  rw [he,recordedExposure,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,solid_exposure r c ht hl]
  exact ⟨rfl,rfl⟩

end Kasumi.Impact.Atlas.Rail.AppMaterial
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.lower
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.upper
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.check_iff
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.design_range
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.time_range
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.record_exposure
