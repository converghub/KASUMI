import ImpactGermFront

/-! Exact range of the irreversible power for fixed fields, entropy
values and two constitutive germs. This uses the Caloric class. Global
positivity of pressure, convexity, a common energy floor and a sign on
the reversible work are additional restrictions. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine

variable {l r : Body} {x : X} {ν : Vec} {D a b q : ℝ} {u v : Caloric}

theorem tune_forward (h : SolidFront l r x ν D u a b) (hm : 0 < rate l x ν D)
    (hs : a < b) (hv : volume l x ≠ volume r x) (hq : 0 < q) :
    let v := tune u (volume l x) (volume r x) a b (q / rate l x ν D)
    Preserves u v ∧ Alternative l r x ν D u v a b ∧ heating l r x ν D v a b = q := by
  have ht := tune_spec (inv_pos.mpr h.right.density) hv hs h.right.thermal.continuousAt
    (div_pos hq hm)
  obtain ⟨ha,he⟩ := forward h hm ht
  exact ⟨ht.toPreserves,ha,he.trans (mul_div_cancel₀ q hm.ne')⟩

theorem tune_backward (h : SolidFront l r x ν D u a b) (hm : rate l x ν D < 0)
    (hs : b < a) (hv : volume l x ≠ volume r x) (hq : 0 < q) :
    let v := tune u (volume r x) (volume l x) b a (q / -rate l x ν D)
    Preserves u v ∧ Alternative l r x ν D u v a b ∧ heating l r x ν D v a b = q := by
  have ht := tune_spec (inv_pos.mpr h.left.density) hv.symm hs h.left.thermal.continuousAt
    (div_pos hq (neg_pos.mpr hm))
  obtain ⟨ha,he⟩ := backward h hm ht
  exact ⟨ht.toPreserves,ha,he.trans (mul_div_cancel₀ q (neg_pos.mpr hm).ne')⟩

theorem arbitrary (h : SolidFront l r x ν D u a b) (hm : 0 < rate l x ν D)
    (hs : a < b) (hv : volume l x ≠ volume r x) (hq : 0 < q) :
    ∃ v : Caloric, Agrees u v (volume l x) a ∧ Agrees u v (volume r x) b ∧
      SolidFront l r x ν D v a b ∧ heating l r x ν D v a b = q := by
  obtain ⟨_,ha,he⟩ := tune_forward h hm hs hv hq
  exact ⟨_,ha.left,ha.right,ha.front,he⟩

theorem either_direction (h : SolidFront l r x ν D u a b)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x) (hq : 0 < q) :
    ∃ v, Preserves u v ∧ Alternative l r x ν D u v a b ∧ heating l r x ν D v a b = q := by
  rcases lt_or_gt_of_ne h.crossing with hm|hm
  · have hb := (sub_nonpos.mp (nonpos_of_mul_nonneg_right h.entropy hm)).lt_of_ne hs.symm
    exact ⟨_,tune_backward h hm hb hv hq⟩
  have hb := (sub_nonneg.mp (nonneg_of_mul_nonneg_right h.entropy hm)).lt_of_ne hs
  exact ⟨_,tune_forward h hm hb hv hq⟩

theorem attainable_iff (h : SolidFront l r x ν D u a b)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x) (q : ℝ) :
    (∃ v, Alternative l r x ν D u v a b ∧ heating l r x ν D v a b = q) ↔ 0 < q := by
  constructor
  · rintro ⟨v,ha,rfl⟩
    exact (heating_sign ha.front).2.mpr hs
  intro hq
  obtain ⟨v,_,ha⟩ := either_direction h hs hv hq
  exact ⟨v,ha⟩

theorem equal_volume (h : SolidFront l r x ν D u a b) (hv : volume l x = volume r x) :
    heating l r x ν D u a b = rate l x ν D * (r.e x - l.e x) := by
  unfold heating
  simp only [h.left.energy,h.right.energy,hv,ite_self]

theorem fixed_cases (h : SolidFront l r x ν D u a b) (h' : SolidFront l r x ν D v a b)
    (hf : a = b ∨ volume l x = volume r x) :
    heating l r x ν D v a b = heating l r x ν D u a b := by
  rcases hf with rfl|hv
  · unfold heating
    simp
  rw [equal_volume h hv,equal_volume h' hv]

theorem exact_range (h : SolidFront l r x ν D u a b) (q : ℝ) :
    (∃ v, Alternative l r x ν D u v a b ∧ heating l r x ν D v a b = q) ↔
      if a = b ∨ volume l x = volume r x then q = heating l r x ν D u a b else 0 < q := by
  split
  · rename_i hf
    constructor
    · rintro ⟨v,ha,rfl⟩
      exact fixed_cases h ha.front hf
    intro he
    exact ⟨u,⟨Filter.EventuallyEq.rfl,Filter.EventuallyEq.rfl,h⟩,he.symm⟩
  rename_i hn
  exact attainable_iff h (not_or.mp hn).1 (not_or.mp hn).2 q

theorem no_finite_radius (h : SolidFront l r x ν D u a b)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x) (estimate radius : ℝ) :
    ∃ v, Preserves u v ∧ Alternative l r x ν D u v a b ∧
      radius < |heating l r x ν D v a b - estimate| := by
  obtain ⟨q,hq⟩ := exists_gt (max 0 (radius+estimate))
  obtain ⟨hp,he⟩ := max_lt_iff.mp hq
  obtain ⟨v,hr,ha,hv'⟩ := either_direction h hs hv hp
  refine ⟨v,hr,ha,?_⟩
  rw [hv']
  exact (lt_sub_iff_add_lt.mpr he).trans_le (le_abs_self _)

/-- An estimator may use all fixed fields and both entropy values.
Its dependence on the caloric law factors through the two germs. -/
theorem no_minimax (h : SolidFront l r x ν D u a b)
    (hs : a ≠ b) (hv : volume l x ≠ volume r x) (predict : Caloric → ℝ)
    (hloc : ∀ v, Agrees u v (volume l x) a → Agrees u v (volume r x) b → predict v = predict u)
    (radius : ℝ) : ∃ v, Preserves u v ∧ Alternative l r x ν D u v a b ∧
      radius < |heating l r x ν D v a b - predict v| := by
  obtain ⟨v,hr,ha,he⟩ := no_finite_radius h hs hv (predict u) radius
  exact ⟨v,hr,ha,by rwa [hloc v ha.left ha.right]⟩

theorem identifiable_iff (h : SolidFront l r x ν D u a b) :
    (∀ v, Preserves u v → Alternative l r x ν D u v a b →
      heating l r x ν D v a b = heating l r x ν D u a b) ↔
    a = b ∨ volume l x = volume r x := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨hs,hv⟩ := not_or.mp hn
    obtain ⟨v,hr,ha,hq⟩ := no_finite_radius h hs hv (heating l r x ν D u a b) 0
    rw [he v hr ha,sub_self,abs_zero] at hq
    exact lt_irrefl _ hq
  exact fun hf _ _ ha => fixed_cases h ha.front hf

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.tune_forward
#print axioms Kasumi.Impact.Interface.Germ.tune_backward
#print axioms Kasumi.Impact.Interface.Germ.arbitrary
#print axioms Kasumi.Impact.Interface.Germ.either_direction
#print axioms Kasumi.Impact.Interface.Germ.attainable_iff
#print axioms Kasumi.Impact.Interface.Germ.equal_volume
#print axioms Kasumi.Impact.Interface.Germ.fixed_cases
#print axioms Kasumi.Impact.Interface.Germ.exact_range
#print axioms Kasumi.Impact.Interface.Germ.no_finite_radius
#print axioms Kasumi.Impact.Interface.Germ.no_minimax
#print axioms Kasumi.Impact.Interface.Germ.identifiable_iff
