import ImpactSixValue
import ImpactEnvelopeHeat

/-! Both shock germs are fixed independently of all six additional sites. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Six
open Filter Set Site
open scoped Topology

theorem reference_good : Good cone F0 := fun y => (reference_bounded y).1

def ends : Ends where
  L := x L
  R := x R
  up := F0
  down := F0
  density := site_positive R
  compression := by norm_num [x,site,data,fst]
  entropy := by norm_num [x,site,data,snd]
  left := Eventually.of_forall reference_good
  right := Eventually.of_forall reference_good
  forward := strict_support positive_convex (fun y _ => reference_good y)
    (site_positive L) (site_positive R) (x_injective.ne (by decide))
  backward := strict_support positive_convex (fun y _ => reference_good y)
    (site_positive R) (site_positive L) (x_injective.ne (by decide))

def m := Real.sqrt (1/2)

theorem m_pos : 0 < m := by unfold m; positivity

theorem m_sq : m^2 = 1/2 := Real.sq_sqrt (by norm_num)

theorem corner_eq : corner ends = p := rfl

variable {F : Plane → ℝ} {S : Set Plane}

theorem fits_anchored : Fits F0 F (anchored S) ↔ Matches ends F ∧ Fits F0 F S := by
  constructor
  · intro h
    exact ⟨⟨h _ (Or.inl rfl),h _ (Or.inr (Or.inl rfl))⟩,fun y hy => h y (subset_anchored hy)⟩
  · rintro ⟨⟨hl,hr⟩,hs⟩ y (rfl|rfl|hy)
    · exact hl
    · exact hr
    · exact hs y hy

theorem endpoint_data (h : Matches ends F) :
    F ends.L = 232 ∧ F ends.R = 532 ∧
    pval F ends.L = 10 ∧ pval F ends.R = 20 ∧
    tval F ends.L = 2 ∧ tval F ends.R = 6 := by
  have hl : F =ᶠ[𝓝 (x L)] F0 := h.1
  have hr : F =ᶠ[𝓝 (x R)] F0 := h.2
  simp only [ends,hl.eq_of_nhds,hr.eq_of_nhds,pval,tval,hl.fderiv_eq,hr.fderiv_eq]
  simp only [x,(reference_data L).1,(reference_data R).1,(reference_data L).2,(reference_data R).2]
  norm_num [gradient,data,slope_apply,fst,snd]

theorem shock (h : Matches ends F) :
    0 < m ∧ 0 < ends.R 0 ∧ ends.R 0 < ends.L 0 ∧ ends.L 1 < ends.R 1 ∧
    0 < m * (ends.R 1 - ends.L 1) ∧
    m^2 * (ends.L 0 - ends.R 0) = pval F ends.R - pval F ends.L ∧
    F ends.R - F ends.L = 300 ∧
    F ends.R - F ends.L = (pval F ends.L + pval F ends.R)/2 * (ends.L 0 - ends.R 0) := by
  obtain ⟨hl,hr,hp,hq,_⟩ := endpoint_data h
  refine ⟨m_pos,ends.density,ends.compression,ends.entropy,
    mul_pos m_pos (sub_pos.mpr ends.entropy),?_⟩
  rw [hl,hr,hp,hq,m_sq]
  norm_num [ends,x,site,data,fst]

theorem stationary_flux (h : Matches ends F) :
    let vL := m * ends.L 0
    let vR := m * ends.R 0
    vL / ends.L 0 = m ∧ vR / ends.R 0 = m ∧
    m*vL + pval F ends.L = m*vR + pval F ends.R ∧
    m*(F ends.L + vL^2/2) + pval F ends.L*vL =
      m*(F ends.R + vR^2/2) + pval F ends.R*vR := by
  dsimp only
  obtain ⟨hl,hr,hp,hq,_⟩ := endpoint_data h
  refine ⟨mul_div_cancel_right₀ _ (ends.density.trans ends.compression).ne',
    mul_div_cancel_right₀ _ ends.density.ne',?_,?_⟩
  · rw [hp,hq,← mul_assoc,← mul_assoc,← sq,m_sq]
    norm_num [ends,x,site,data,fst]
  · rw [hl,hr,hp,hq,mul_pow,mul_pow,m_sq]
    simp only [ends,x,site,data,fst]
    ring

def rate (u : ℝ) := m * (532-u)

def heats (S : Set Plane) : Set ℝ :=
  {q | ∃ F, BoundedLaw 1 F ∧ Fits F0 F S ∧ heat ends m F = q}

theorem heat_eq (h : Matches ends F) : heat ends m F = rate (F p) := by
  rw [heat,(endpoint_data h).2.1,corner_eq,rate]

theorem rate_injective : Function.Injective rate := by
  intro v w he
  exact sub_right_inj.mp (mul_left_cancel₀ m_pos.ne' he)

theorem rate_window (v : ℝ) :
    rate v ∈ Ioo (31*m) (32*m) ↔ v ∈ Ioo 500 501 := by
  rw [mem_Ioo,mem_Ioo,rate,mul_comm 31 m,mul_comm 32 m,
    mul_lt_mul_left m_pos,mul_lt_mul_left m_pos]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

theorem heats_image (hl : x L ∈ S) (hr : x R ∈ S) : heats S = rate '' values S := by
  ext q
  constructor
  · rintro ⟨F,hF,he,rfl⟩
    exact ⟨F p,⟨F,hF,he,rfl⟩,(heat_eq ⟨he _ hl,he _ hr⟩).symm⟩
  · rintro ⟨v,⟨F,hF,he,rfl⟩,rfl⟩
    exact ⟨F,hF,he,heat_eq ⟨he _ hl,he _ hr⟩⟩

theorem exact_heats : heats measured = Ioo (31*m) (32*m) := by
  rw [heats_image (S := measured) ⟨L,rfl⟩ ⟨R,rfl⟩,exact_values]
  ext q
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (rate_window v).mpr hv
  · intro hq
    have he : rate (532 - q/m) = q := by
      rw [rate,sub_sub_cancel,mul_div_cancel₀ _ m_pos.ne']
    exact ⟨_,(rate_window _).mp (he.symm ▸ hq),he⟩

end Kasumi.Impact.Envelope.Six
#print axioms Kasumi.Impact.Envelope.Six.reference_good
#print axioms Kasumi.Impact.Envelope.Six.m_pos
#print axioms Kasumi.Impact.Envelope.Six.m_sq
#print axioms Kasumi.Impact.Envelope.Six.corner_eq
#print axioms Kasumi.Impact.Envelope.Six.fits_anchored
#print axioms Kasumi.Impact.Envelope.Six.endpoint_data
#print axioms Kasumi.Impact.Envelope.Six.shock
#print axioms Kasumi.Impact.Envelope.Six.stationary_flux
#print axioms Kasumi.Impact.Envelope.Six.heat_eq
#print axioms Kasumi.Impact.Envelope.Six.rate_injective
#print axioms Kasumi.Impact.Envelope.Six.rate_window
#print axioms Kasumi.Impact.Envelope.Six.heats_image
#print axioms Kasumi.Impact.Envelope.Six.exact_heats
