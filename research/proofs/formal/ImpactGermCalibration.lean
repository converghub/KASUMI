import ImpactGermMixed

/-! Exact range after arbitrary extra calibration. For smooth laws, the
range with exact energy samples agrees with the range when those same
samples are upgraded to full germs, both trace germs are added and a
positive temperature is preserved everywhere it was present. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine Set

def Measured (K : Set (ℝ × ℝ)) (l r : Body) (x : X) (ν : Vec) (D : ℝ)
    (u : Caloric) (a b q : ℝ) :=
  ∃ v, Smooth v ∧ ValuesOn K u v ∧ SolidFront l r x ν D v a b ∧ heating l r x ν D v a b = q

def Reproduced (K : Set (ℝ × ℝ)) (l r : Body) (x : X) (ν : Vec) (D : ℝ)
    (u : Caloric) (a b q : ℝ) :=
  ∃ v, Preserves u v ∧ GermsOn K u v ∧ Alternative l r x ν D u v a b ∧
    heating l r x ν D v a b = q

def Permitted (K : Set (ℝ × ℝ)) (l r : Body) (x : X) (ν : Vec) (D : ℝ)
    (u : Caloric) (a b q : ℝ) :=
  q = heating l r x ν D u a b ∨
  a ≠ b ∧ volume l x ≠ volume r x ∧ 0 < q ∧
    Gap K u (mixed l r x ν D a b).1 (mixed l r x ν D a b).2 (required l r x ν D q)

variable {K : Set (ℝ × ℝ)} {l r : Body} {x : X} {ν : Vec} {D a b q : ℝ} {u : Caloric}

theorem measured_permitted (h : SolidFront l r x ν D u a b) (hu : Smooth u)
    (hq : Measured K l r x ν D u a b q) : Permitted K l r x ν D u a b q := by
  obtain ⟨v,hv,he,hf,rfl⟩ := hq
  by_cases ht : heating l r x ν D v a b = heating l r x ν D u a b
  · exact Or.inl ht
  have hn := not_or.mp (fun hf' => ht (fixed_cases h hf hf'))
  have hop : mixed l r x ν D a b ∉ closure K :=
    fun hc => ht ((heat_eq_iff h hf).mpr (known_limit hu hv (mixed_positive h) he hc))
  refine Or.inr ⟨hn.1,hn.2,(heating_sign hf).2.mpr hn.1,?_⟩
  rw [←(heat_iff_value hf _).mp rfl]
  exact gap_required hu hv (mixed_positive h) he hop

theorem permitted_reproduced (h : SolidFront l r x ν D u a b) (hu : Smooth u)
    (hq : Permitted K l r x ν D u a b q) : Reproduced K l r x ν D u a b q := by
  rcases hq with rfl|⟨hs,hv,hp,hg⟩
  · exact ⟨u,⟨id,fun _ _ => id⟩,fun _ _ => Filter.EventuallyEq.rfl,
      ⟨Filter.EventuallyEq.rfl,Filter.EventuallyEq.rfl,h⟩,rfl⟩
  obtain ⟨hd,ht⟩ := orientation h hs hv
  have hm := abs_pos.mpr h.crossing
  rw [required,←outlet_value h] at hg
  obtain ⟨v,hv',hk⟩ := gap_tune hu (mixed_positive h) hd ht (div_pos hp hm) hg
  obtain ⟨ha,he⟩ := tuned_mixed h hv'
  exact ⟨v,hv'.toPreserves,hk,ha,he.trans (mul_div_cancel₀ q hm.ne')⟩

theorem reproduced_measured (hu : Smooth u)
    (hq : Reproduced K l r x ν D u a b q) : Measured K l r x ν D u a b q := by
  obtain ⟨v,hv,hk,ha,he⟩ := hq
  exact ⟨v,hv.smooth hu,values_of_germs hk,ha.front,he⟩

theorem samples_iff_germs (h : SolidFront l r x ν D u a b) (hu : Smooth u)
    (K : Set (ℝ × ℝ)) (q : ℝ) :
    Measured K l r x ν D u a b q ↔ Reproduced K l r x ν D u a b q :=
  ⟨fun hq => permitted_reproduced h hu (measured_permitted h hu hq),reproduced_measured hu⟩

theorem calibrated_range (h : SolidFront l r x ν D u a b) (hu : Smooth u)
    (K : Set (ℝ × ℝ)) (q : ℝ) :
    Reproduced K l r x ν D u a b q ↔ Permitted K l r x ν D u a b q :=
  ⟨fun hq => measured_permitted h hu (reproduced_measured hu hq),permitted_reproduced h hu⟩

theorem calibration_window (h : SolidFront l r x ν D u a b) (hu : Smooth u)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x) (hn : mixed l r x ν D a b ∉ closure K) :
    ∃ L H, 0 ≤ L ∧ L < heating l r x ν D u a b ∧ heating l r x ν D u a b < H ∧
      ∀ q, L < q → q < H → Reproduced K l r x ν D u a b q := by
  obtain ⟨L,H,hL,hH,hg⟩ := gap_window hu (mixed_positive h) hn
  let E := outletEnergy l r x ν D
  let m := |rate l x ν D|
  have hm : 0 < m := abs_pos.mpr h.crossing
  refine ⟨max 0 ((E-H)*m),(E-L)*m,le_max_left _ _,
    max_lt ((heating_sign h).2.mpr hs) ?_,?_,fun q hl hh => ?_⟩
  · rw [mixed_heat h,mul_comm |rate l x ν D|]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_left hH _) hm
  · rw [mixed_heat h,mul_comm |rate l x ν D|]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_left hL _) hm
  obtain ⟨hp,hq⟩ := max_lt_iff.mp hl
  apply permitted_reproduced h hu
  refine Or.inr ⟨hs,hv,hp,hg _ ?_ ?_⟩
  · rw [required,lt_sub_comm]
    exact (div_lt_iff₀ hm).mpr hh
  rw [required,sub_lt_comm]
  exact (lt_div_iff₀ hm).mpr hq

theorem calibrated_identifiable (h : SolidFront l r x ν D u a b) (hu : Smooth u)
    (K : Set (ℝ × ℝ)) :
    (∀ q, Reproduced K l r x ν D u a b q → q = heating l r x ν D u a b) ↔
      a = b ∨ volume l x = volume r x ∨ mixed l r x ν D a b ∈ closure K := by
  constructor
  · intro hq
    by_contra! hn
    obtain ⟨L,H,_,hl,hh,hr⟩ := calibration_window h hu hn.1 hn.2.1 hn.2.2
    obtain ⟨q,h₁,h₂⟩ := exists_between hl
    exact h₂.ne (hq q (hr q h₁ (h₂.trans hh)))
  intro hn q hq
  obtain ⟨v,hv,he,hf,rfl⟩ := reproduced_measured hu hq
  rcases hn with hs|hd|hc
  · exact fixed_cases h hf (Or.inl hs)
  · exact fixed_cases h hf (Or.inr hd)
  exact (heat_eq_iff h hf).mpr (known_limit hu hv (mixed_positive h) he hc)

theorem finite_identifiable (h : SolidFront l r x ν D u a b) (hu : Smooth u)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x) (hk : K.Finite) :
    (∀ q, Reproduced K l r x ν D u a b q → q = heating l r x ν D u a b) ↔
      mixed l r x ν D a b ∈ K := by
  simp only [calibrated_identifiable h hu,hk.isClosed.closure_eq,hs,hv,false_or]

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.measured_permitted
#print axioms Kasumi.Impact.Interface.Germ.permitted_reproduced
#print axioms Kasumi.Impact.Interface.Germ.reproduced_measured
#print axioms Kasumi.Impact.Interface.Germ.samples_iff_germs
#print axioms Kasumi.Impact.Interface.Germ.calibrated_range
#print axioms Kasumi.Impact.Interface.Germ.calibration_window
#print axioms Kasumi.Impact.Interface.Germ.calibrated_identifiable
#print axioms Kasumi.Impact.Interface.Germ.finite_identifiable
