import ImpactFluxCompression

/-! For the isentropic reference defect, use a cubic term with the actual shock secant modulus and impedance. Its exact correction is a bijection from positive jumps to the interval (1,3) for every stiffened gas individually. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable (a : Fluid) {d : ℝ}


def predictor (a : Fluid) (d : ℝ) := (a.g.γ+1)*d^3/(12*a.K d*a.Z d)

theorem predictor_pos (hd : 0 < d) : 0 < predictor a d := by
  have hk := a.K_pos hd.le
  have hz := a.Z_pos hd.le
  have hg := a.g.exponent
  unfold predictor
  positivity

theorem exact (hd : 0 < d) :
    a.heat d = predictor a d*normalized a.g.γ (a.r d) := by
  have hk := a.K_pos hd.le
  have hz := a.Z_pos hd.le
  have hr := a.r_pos hd.le
  have hp : 0 < a.g.γ+1 := by linarith [a.g.exponent]
  have he : a.r d-1 = d*a.r d/a.K d := by
    rw [eq_div_iff hk.ne']
    linarith only [Caloric.compression a hd.le]
  have hu : a.s d = a.K d / a.Z d := (eq_div_iff hz.ne').mpr (by rw [mul_comm,a.Zs hd.le])
  rw [Shape.flux a hd,hu,predictor,normalized,cubic,he]
  field_simp
  ring

theorem sandwich (hd : 0 < d) : predictor a d < a.heat d ∧ a.heat d < 3*predictor a d := by
  have hp := predictor_pos a hd
  have hm := a.r_gt hd
  rw [exact a hd,mul_comm 3]
  exact ⟨lt_mul_of_one_lt_right hp (lower a.g.exponent hm),
    mul_lt_mul_of_pos_left (upper a.g.exponent hm (compression_lt a hd.le)) hp⟩

def correction (a : Fluid) (d : ℝ) := a.heat d/predictor a d

theorem correction_eq (hd : 0 < d) :
    correction a d = normalized a.g.γ (a.r d) := by
  rw [correction,exact a hd,mul_div_cancel_left₀ _ (predictor_pos a hd).ne']

theorem strictly : StrictMonoOn (correction a) (Ioi 0) := by
  intro l hl u hu he
  change 0 < l at hl
  change 0 < u at hu
  rw [correction_eq a hl,correction_eq a hu]
  exact increasing a.g.exponent (a.r_gt hl) (a.r_gt hu)
    (compression_increases a (le_of_lt hl) (le_of_lt hu) he)

theorem sharp : BijOn (correction a) (Ioi 0) (Ioo 1 3) :=
  ((bijection a.g.exponent).comp (compression a)).congr (fun _ hd => (correction_eq a hd).symm)

theorem uniform (l u : ℝ) :
    (∀ d : ℝ, 0 < d → l*predictor a d ≤ a.heat d ∧ a.heat d ≤ u*predictor a d) ↔
      l ≤ 1 ∧ 3 ≤ u := by
  constructor
  · intro h
    have hs (q : ℝ) (hq : q ∈ Ioo (1:ℝ) 3) : l ≤ q ∧ q ≤ u := by
      obtain ⟨z,hz,rfl⟩ := (sharp a).surjOn hq
      rw [correction,le_div_iff₀ (predictor_pos a hz),div_le_iff₀ (predictor_pos a hz)]
      exact h z hz
    constructor
    · by_contra! he
      obtain ⟨z,hz,hz'⟩ := exists_between (lt_min he (show (1:ℝ)<3 by norm_num))
      exact not_le.mpr (lt_min_iff.mp hz').1 (hs z ⟨hz,(lt_min_iff.mp hz').2⟩).1
    by_contra! he
    obtain ⟨z,hz,hz'⟩ := exists_between (max_lt he (show (1:ℝ)<3 by norm_num))
    exact not_le.mpr (max_lt_iff.mp hz).1 (hs z ⟨(max_lt_iff.mp hz).2,hz'⟩).2
  rintro ⟨hl,hu⟩ d hd
  have hp := (predictor_pos a hd).le
  exact ⟨(mul_le_of_le_one_left hp hl).trans (sandwich a hd).1.le,
    (sandwich a hd).2.le.trans (mul_le_mul_of_nonneg_right hu hp)⟩

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.predictor_pos
#print axioms Kasumi.Impact.CubicFlux.exact
#print axioms Kasumi.Impact.CubicFlux.sandwich
#print axioms Kasumi.Impact.CubicFlux.correction_eq
#print axioms Kasumi.Impact.CubicFlux.strictly
#print axioms Kasumi.Impact.CubicFlux.sharp
#print axioms Kasumi.Impact.CubicFlux.uniform
