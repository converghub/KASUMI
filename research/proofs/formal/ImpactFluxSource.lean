import ImpactFluxCompare

/-! The saved experiment fixes the exponent, density and velocity loss. Template states may have any admissible pressure offset, reference energy and heat capacity. -/
namespace Kasumi.Impact.CubicFlux.Certificate
open Set

variable {α w t q : ℚ} {n : ℕ}


structure Source where
  g : ℚ
  ρ : ℚ
  u : ℚ
  B : ℚ

def checked (s : Source) := decide (1 < s.g ∧ 0 < s.ρ ∧ 0 < s.u ∧
  0 < s.B ∧ s.B = (s.g+1)*s.ρ*s.u^3/12)

def parameter (s : Source) := 2/(s.g+1)

def agrees (s : Source) (a : Fluid) := a.g.γ = s.g ∧ a.ρ = s.ρ

def calibrated (s : Source) := (∃ a : Fluid, agrees s a) ∧
  0 < (s.u:ℝ) ∧ 0 < (s.B:ℝ) ∧ ∀ a, agrees s a → scale a s.u = s.B

variable {s : Source} {a : Fluid}

theorem calibration (h : checked s) : calibrated s := by
  rw [checked,decide_eq_true_eq] at h
  obtain ⟨hg,hp,hu,hb,he⟩ := h
  have hg' : 1 < (s.g:ℝ) := by exact_mod_cast hg
  refine ⟨⟨⟨⟨s.g,0,0,1,hg',le_rfl,zero_lt_one⟩,s.ρ,1,
    by exact_mod_cast hp,by change (0:ℝ) < 1+0; norm_num⟩,rfl,rfl⟩,
    by exact_mod_cast hu,by exact_mod_cast hb,?_⟩
  rintro a ⟨h₁,h₂⟩
  rw [scale,baseline,h₁,h₂,he]
  push_cast
  rfl

theorem parameter_mem (h : checked s) : parameter s ∈ Ioo (0:ℚ) 1 := by
  rw [checked,decide_eq_true_eq] at h
  have hg := h.1
  exact ⟨div_pos two_pos (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩

theorem cast_parameter (ha : agrees s a) : (parameter s:ℝ) = alpha a.g.γ := by
  rw [parameter,alpha,ha.1]
  push_cast
  rfl

theorem specimen {p : Fluid × ℝ} (h : checked s) (ha : agrees s a)
    (hp : data a s.u p) :
    p.1.heat p.2 = s.B*value (parameter s) (strength (mach p)) := by
  rcases p with ⟨b,d⟩
  rw [cast_parameter ha,← (calibration h).2.2.2 a ha]
  exact forward a hp

theorem included {v : ℝ} (hb : 0 < (s.B:ℝ)) {l z : ℚ}
    (he : v ∈ Icc ((l/s.B:ℚ):ℝ) ((z/s.B:ℚ):ℝ)) :
    (s.B:ℝ)*v ∈ Icc (l:ℝ) (z:ℝ) := by
  rw [mem_Icc,Rat.cast_div,Rat.cast_div,div_le_iff₀ hb,le_div_iff₀ hb,mul_comm v] at he
  exact he

end Kasumi.Impact.CubicFlux.Certificate
#print axioms Kasumi.Impact.CubicFlux.Certificate.calibration
#print axioms Kasumi.Impact.CubicFlux.Certificate.parameter_mem
#print axioms Kasumi.Impact.CubicFlux.Certificate.cast_parameter
#print axioms Kasumi.Impact.CubicFlux.Certificate.specimen
#print axioms Kasumi.Impact.CubicFlux.Certificate.included
