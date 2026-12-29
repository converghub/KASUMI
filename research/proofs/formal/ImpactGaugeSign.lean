import ImpactGaugeRadical

/-! Sign certificates at rational levels, interpreted over the reals. The
inputs to each comparison must enclose the displayed mathematical quantities.
The certificate need not decide a sign on an interval straddling zero. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

def pistonSq (o : Shot) := o.d^2 / (o.ρ*o.K)
def loadSq (L : Load) (x : ℝ) := x^2 / (L.C + L.B*x)
def compressSq (o : Shot) (x g : ℝ) := (x-o.d)^2 / impedanceSq o x g
def key (o : Shot) (L : Load) (x g : ℝ) :=
  compressionKey (pistonSq o) (loadSq L x) (compressSq o x g)

variable {o : Shot} {a : Fluid} {L : Load} {x g l r : ℝ}

theorem piston_square (o : Shot) : pistonSq o = o.piston^2 := by
  rw [Shot.piston,div_pow,Shot.Z,Real.sq_sqrt (mul_pos o.density o.K_pos).le,pistonSq]

theorem load_square (L : Load) (hx : 0 ≤ x) : loadSq L x = (L.v x)^2 := by
  rw [Load.v,div_pow,L.Z_sq hx,loadSq]

theorem compression_sign (L : Load) (hx : o.d ≤ x) (hg : 1 ≤ g) :
    SameSign (margin o L x g) (key o L x g) := by
  have hs := sign_compression (piston_pos o).le (L.nonneg (o.rise.le.trans hx))
    (div_nonneg (sub_nonneg.mpr hx) (Real.sqrt_nonneg (impedanceSq o x g)))
  rw [div_pow,Real.sq_sqrt (impedance_positive hx hg).le] at hs
  rw [key,piston_square,load_square L (o.rise.le.trans hx),compressSq,margin,trial,
    if_pos hx,compress]
  exact hs

theorem compression_pressure (ha : Fits o a) (L : Load) (hx : o.d ≤ x) :
    (x ≤ (incident o a).star L ↔ 0 ≤ key o L x a.g.γ) ∧
    ((incident o a).star L ≤ x ↔ key o L x a.g.γ ≤ 0) ∧
    ((incident o a).star L = x ↔ key o L x a.g.γ = 0) := by
  have hp := o.rise.trans_le hx
  have h := compression_sign L hx a.g.exponent.le
  exact ⟨(pressure_ge_iff ha L hp).trans h.2,(pressure_le_iff ha L hp).trans h.1,
    (pressure_eq_iff ha L hp).trans (sign_zero h)⟩

theorem gap_negative {A B C : ℝ} (hb : gap A B C ∈ Icc l r) (hr : r < 0) :
    compressionKey A B C < 0 := by
  rw [compressionKey,if_pos (hb.2.trans_lt hr)]
  norm_num

theorem discriminant_enclosure {A B C p q : ℝ} (hb : gap A B C ∈ Icc l r) (hl : 0 ≤ l)
    (hv : discriminant A B C ∈ Icc p q) : compressionKey A B C ∈ Icc p q := by
  rwa [compressionKey,if_neg (not_lt.mpr (hl.trans hb.1))]

def soundSq (o : Shot) (g : ℝ) := 4*ref o g / ((g-1)^2*stiffDensity o)
def releaseTarget (o : Shot) (L : Load) (x g : ℝ) :=
  1 + Real.sqrt (pistonSq o / soundSq o g) - Real.sqrt (loadSq L x / soundSq o g)

theorem sound_square (o : Shot) (hg : 1 < g) :
    soundSq o g = (2*sound o g/(g-1))^2 := by
  rw [div_pow,mul_pow,sound,Real.sq_sqrt
    (div_pos (ref_positive o hg.le) (stiff_density_pos o)).le,soundSq]
  have hd := stiff_density_pos o
  have hm := sub_pos.mpr hg
  field_simp
  ring

theorem release_target (o : Shot) (L : Load) (hx : 0 < x) (hg : 1 < g) :
    releaseTarget o L x g = 1 + (o.piston-L.v x)/(2*sound o g/(g-1)) := by
  have hp := div_pos (mul_pos zero_lt_two (sound_positive o hg.le)) (sub_pos.mpr hg)
  rw [releaseTarget,sound_square o hg,piston_square,load_square L hx.le,←div_pow,←div_pow,
    Real.sqrt_sq (div_pos (piston_pos o) hp).le,Real.sqrt_sq (div_pos (L.positive hx) hp).le]
  ring

theorem release_zero (L : Load) (hx : 0 < x) (hd : x < o.d) (hg : g ∈ o.allowed) :
    margin o L x g = 0 ↔ releaseTarget o L x g = (ratio o x g)^exponent g := by
  have hp := div_pos (mul_pos zero_lt_two (sound_positive o hg.1.le)) (sub_pos.mpr hg.1)
  rw [release_target o L hx hg.1,margin,trial,if_neg (not_le.mpr hd),
    release_formula hx (allowed_closed hg) hg.1,mul_div_right_comm,
    add_comm (1:ℝ),←eq_sub_iff_add_eq,div_eq_iff hp.ne']
  constructor <;> intro h <;> linarith only [h]

theorem power_test {z t e : ℝ} {m n : ℕ} (ht : 0 < t) (hn : n ≠ 0)
    (he : e * (n:ℝ) = (m:ℝ)) : z = t^e ↔ 0 < z ∧ z^n = t^m := by
  have hp := Real.rpow_pos_of_pos ht e
  have h : (t^e)^n = t^m := by
    rw [←Real.rpow_mul_natCast ht.le,he,Real.rpow_natCast]
  constructor
  · rintro rfl
    exact ⟨hp,h⟩
  · rintro ⟨hz,heq⟩
    exact (pow_left_inj₀ hz.le hp.le hn).mp (heq.trans h.symm)

/-- At positive release levels, exact positive bases make the integer
test necessary and sufficient. A bound on the exponent denominator is
only a computational cutoff. -/
theorem exact_release (ha : Fits o a) (L : Load) (hx : 0 < x) (hd : x < o.d)
    {m n : ℕ} (hn : n ≠ 0) (he : exponent a.g.γ * (n:ℝ) = (m:ℝ)) :
    (incident o a).star L = x ↔
      0 < releaseTarget o L x a.g.γ ∧
      releaseTarget o L x a.g.γ ^ n = ratio o x a.g.γ ^ m := by
  rw [pressure_eq_iff ha L hx,release_zero L hx hd ha.allowed]
  exact power_test (ratio_positive hx (allowed_closed ha.allowed)) hn he

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.piston_square
#print axioms Kasumi.Impact.Gauge.load_square
#print axioms Kasumi.Impact.Gauge.compression_sign
#print axioms Kasumi.Impact.Gauge.compression_pressure
#print axioms Kasumi.Impact.Gauge.gap_negative
#print axioms Kasumi.Impact.Gauge.discriminant_enclosure
#print axioms Kasumi.Impact.Gauge.sound_square
#print axioms Kasumi.Impact.Gauge.release_target
#print axioms Kasumi.Impact.Gauge.release_zero
#print axioms Kasumi.Impact.Gauge.power_test
#print axioms Kasumi.Impact.Gauge.exact_release
