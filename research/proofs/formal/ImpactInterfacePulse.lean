import ImpactInterfaceState

/-! A family of strictly dissipative shocks (normal direction and
compression), transported by an arbitrary uniform velocity. Reversible
and irreversible powers are both strictly positive. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

variable (A : Crystal) {ν : Vec} (v : Vec) {d : ℝ}

theorem crystal_front (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1) (x : X) :
    SolidFront (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d) (thermalEOS A)
      (specificEntropy A 0) (specificEntropy A d) := by
  have hz := (zero_lt_one : (0:ℝ) < 1)
  refine ⟨crystal_state A v hn hz x,crystal_state A v hn hu x,crystal_potential A ν,
    rfl,rfl,?_,?_,?_,?_,fun i k => ?_,fun i => ?_,?_,?_⟩
  · rw [crystal_jac A v hn hu,crystal_jac A v hn hz]
  · rw [crystal_reference A v hn hu,crystal_reference A v hn hz]
  · rw [upstream_rate]
    exact (impedance_pos A d).ne'
  · rw [upstream_rate,downstream_rate A v hn hu]
  · rw [upstream_rate,crystal_reference A v hn hz]
    simp only [increment,crystal,homogeneous,Pi.sub_apply,squeeze,tensor]
    ring
  · have hx (a b : Vec) : dot (a-b) ν = dot a ν - dot b ν := by
      simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
    rw [upstream_rate,crystal_reference A v hn hz,hx]
    change dot (piola A ν (squeeze ν d) i) ν - dot (piola A ν (squeeze ν 0) i) ν -
      (A.p-A.p)*ν i = impedance A d * ((v i - impedance A d * d * ν i) -
        (v i - impedance A 0 * 0 * ν i))
    rw [squeeze_traction A hn hu,squeeze_traction A hn hz]
    ring
  · rw [crystal_work A v hn hz,crystal_work A v hn hu]
    simp only [crystal,homogeneous,squeeze_stored A hn,impedance_sq,temperature]
    ring
  rw [upstream_rate]
  exact (mul_pos (impedance_pos A d) (sub_pos.mpr (crystal_entropy A hd))).le

def compressionPower (A : Crystal) (d : ℝ) := impedance A d * A.p * d
def shockPower (A : Crystal) (d : ℝ) := impedance A d * (A.B / 4) * d^4

theorem crystal_law (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1) (x : X) :
    Law (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d)
      (compressionPower A d) (shockPower A d) 0 0 0 := by
  have h := Law.solid (crystal_front A v hn hd hu x)
  have hθ (δ : ℝ) : Real.exp (specificEntropy A δ) = temperature A δ :=
    Real.exp_log (temperature_pos A δ)
  simp only [isentropic,heating,upstream_rate,if_pos (impedance_pos A d).le,
    volume_crystal,thermalEOS,hθ,temperature] at h
  convert h using 1
  · unfold compressionPower
    ring
  unfold shockPower
  ring

theorem crystal_heat (hd : 0 < d) :
    0 < compressionPower A d ∧ 0 < shockPower A d ∧
    shockPower A d / compressionPower A d = A.B * d^3 / (4 * A.p) := by
  have hm := impedance_pos A d
  have hb := A.stiffening
  have hp := A.compression
  unfold shockPower compressionPower
  refine ⟨by positivity,by positivity,?_⟩
  field_simp
  ring

/-- The longitudinal wave speed in the material coordinate comes from
the tangent of the compressive Piola stress along the loading curve. -/
def sound (A : Crystal) (d : ℝ) := Real.sqrt (A.K + 3 * A.B * d^2)

theorem sound_response (hn : dot ν ν = 1) (hu : d < 1) (i : Axis) :
    HasDerivAt (fun δ => dot (piola A ν (squeeze ν δ) i) ν)
      (-(sound A d)^2 * ν i) d := by
  have hm : sound A d ^ 2 = A.K + 3 * A.B * d^2 :=
    Real.sq_sqrt (add_nonneg A.bulk.le
      (mul_nonneg (mul_nonneg (by norm_num) A.stiffening.le) (sq_nonneg _)))
  have h := ((((hasDerivAt_id' d).const_mul A.K).add
    (((hasDerivAt_id' d).pow 3).const_mul A.B)).neg).mul_const (ν i)
  rw [hm]
  apply HasDerivAt.congr_of_eventuallyEq (h.congr_deriv (by ring))
  filter_upwards [gt_mem_nhds hu] with δ hδ
  rw [squeeze_traction A hn hδ,impedance_sq]
  ring

theorem compressive (hd : 0 < d) : sound A 0 < impedance A d ∧ impedance A d < sound A d := by
  have hp := A.stiffening
  have hk := A.bulk
  have ht : 0 < A.B*d^2 := by positivity
  unfold sound impedance
  constructor <;> apply Real.sqrt_lt_sqrt (by positivity) <;> linarith only [ht]

theorem shock_family (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1) :
    let l := crystal A ν v 0
    let r := crystal A ν v d
    let D := speed A ν v d
    let c := compressionPower A d
    let s := shockPower A d
    0 < c ∧ 0 < s ∧
    (∀ x, Equations l x 0 0 ∧ Equations r x 0 0 ∧
      l.ρ x < r.ρ x ∧ l.θ x < r.θ x ∧ jac (r.F x) < jac (l.F x) ∧
      Law l r x ν D c s 0 0 0 ∧
      normal (thermal r) x ν D - normal (thermal l) x ν D = c+s) := by
  obtain ⟨hc,hs,_⟩ := crystal_heat A hd
  refine ⟨hc,hs,fun x => ⟨crystal_equations A v zero_lt_one x,crystal_equations A v hu x,
    ?_,?_,?_,crystal_law A v hn hd hu x,?_⟩⟩
  · change (1-0:ℝ)⁻¹ < (1-d)⁻¹
    exact (inv_lt_inv₀ (by norm_num) (sub_pos.mpr hu)).mpr (by linarith only [hd])
  · change temperature A 0 < temperature A d
    exact (Real.log_lt_log_iff (temperature_pos A 0) (temperature_pos A d)).mp
      (crystal_entropy A hd)
  · change jac (squeeze ν d) < jac (squeeze ν 0)
    rw [squeeze_jac hn,squeeze_jac hn]
    linarith only [hd]
  simpa only [add_zero] using (jump hn (crystal_law A v hn hd hu x)).2.2.2.1

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.crystal_front
#print axioms Kasumi.Impact.Interface.crystal_law
#print axioms Kasumi.Impact.Interface.crystal_heat
#print axioms Kasumi.Impact.Interface.sound_response
#print axioms Kasumi.Impact.Interface.compressive
#print axioms Kasumi.Impact.Interface.shock_family
