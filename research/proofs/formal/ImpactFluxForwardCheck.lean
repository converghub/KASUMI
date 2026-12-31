import ImpactFluxFixed

/-! A checked forward report exhibits a unique shock for each compatible EOS and validates its heat, correction and measurement status. -/
namespace Kasumi.Impact.CubicFlux.Certificate.Fixed
open Set


def Sound (f : Fixed) (s : Source) :=
  calibrated s ∧ ∀ a, agrees s a →
    (∃! p, data a s.u p ∧ mach p = f.N) ∧
    ∀ p, data a s.u p → mach p = f.N → physicalState f p ∧ result f s p

def check (f : Fixed) (s : Source) :=
  checked s && setting f s && reliable f s && test s f.w f.n f.offer

theorem certify (f : Fixed) (s : Source) (h : check f s) : Sound f s := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs,hc⟩,he⟩,ht⟩ := h
  have hz := hc
  simp only [setting,reliable,decide_eq_true_eq] at hc he
  obtain ⟨hn,hw1,hw2,_,_,_,_,hx⟩ := hc
  have hw : f.w ∈ Ioo (0:ℚ) 1 := ⟨hw1,hw2⟩
  have hi := calibration hs
  refine ⟨hi,?_⟩
  intro a ha
  refine ⟨known a hi.2.1 (by exact_mod_cast hn),?_⟩
  rintro ⟨b,d⟩ hp hm
  have h₁ := state_correct hz ha hp hm
  refine ⟨h₁,?_⟩
  have hv := specimen hs ha hp
  have hg : b.g = a.g := hp.1
  have hd : 0 < d := hp.2.2.1
  have hv' : correction b d = value (parameter s) f.w := by
    rw [← physical b hd,hg,← cast_parameter ha,← h₁.1]
    rfl
  rw [h₁.1] at hv
  have hc := parameter_mem hs
  obtain ⟨hl,hu,hl',hu'⟩ := he
  unfold result
  rw [hv,hv']
  refine ⟨passes hc hw hl hu,included hi.2.2.1 (passes hc hw hl' hu'),?_,tested hs hw ht⟩
  intro hy
  have h₂ : s.g = 2 := of_decide_eq_true (hx.symm.trans hy)
  have h₃ : (parameter s:ℝ) = 2/3 := by rw [parameter,h₂]; norm_num
  have h₄ : ratio (parameter s) f.w = f.r := by
    rw [cast_parameter ha,← h₁.1,← known_ratio a hp]
    exact h₁.2.1
  rw [← h₄,h₃,exact_two (cast_unit hw)]

end Kasumi.Impact.CubicFlux.Certificate.Fixed
#print axioms Kasumi.Impact.CubicFlux.Certificate.Fixed.certify
