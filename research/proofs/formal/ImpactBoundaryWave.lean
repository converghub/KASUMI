import ImpactBoundaryStorage

/-! Scalar formulas in the real arithmetic of the two reflected waves.
The caloric reference and stiffening offsets are retained, including
their contributions in the energy of the full expansion fan. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Film

variable (A : Fluid) (I : Incident) (L : Load)

theorem volume_energy :
    energyDensity A = A.P / (A.g.γ-1) + A.g.pInf + A.ρ * A.g.q := by
  rw [energyDensity,internal,mul_add,mul_div_cancel₀ _ A.density.ne']

theorem compressed_ratio (q : ℝ) :
    A.r q = A.K q / (A.A + (A.g.γ-1) * q / 2) := by
  rw [Fluid.r,show A.K q-q = A.A + (A.g.γ-1) * q / 2 by rw [Fluid.K,Fluid.B]; ring]

def shockHeat (A : Fluid) (q : ℝ) :=
  A.s q * (A.P + q - A.P * A.r q ^ A.g.γ) / (A.r q * (A.g.γ-1))

theorem shock_heat {q : ℝ} (hq : 0 ≤ q) : A.heat q = shockHeat A q := by
  rw [A.formula hq,shockHeat,show A.s q - A.v q = A.s q / A.r q from
    (eq_div_iff (A.r_pos hq).ne').mpr (by rw [mul_comm,A.mass hq]),div_mul_eq_mul_div,div_div]

theorem echo_heat :
    I.reflectHeat L = if I.delta L < 0 then 0 else shockHeat I.post (I.delta L) := by
  split
  · exact (I.no_source L (le_of_lt (by assumption))).2
  rename_i hn
  rw [Incident.reflectHeat,Incident.rise,max_eq_right (le_of_not_gt hn),
    shock_heat _ (le_of_not_gt hn)]

def fanMass := if I.delta L < 0 then Release.slope I.post (I.delta L) else 0

theorem pressure_ratio :
    Fan.tau I.post (I.delta L) = (I.a.P + I.star L) / I.post.P := by
  rw [Fan.tau_eq,I.effective,Incident.delta]
  ring

theorem fan_energy (hn : I.delta L < 0) :
    let A := I.post
    let c := Fan.cStar A (I.delta L)
    fanPart I L =
      (A.P * A.c - (I.a.P + I.star L) * c) * (A.g.γ+1) /
        ((3*A.g.γ-1) * (A.g.γ-1)) +
      A.g.pInf * (I.tip L - I.rear L) + A.g.q * fanMass I L := by
  have he : I.a.P + I.star L = I.post.P + I.delta L := by rw [I.effective,Incident.delta]; ring
  have hc : I.post.g.γ * Fan.slope I.post + Fan.beta I.post =
      (3*I.post.g.γ-1) / (I.post.g.γ+1) := by
    rw [Fan.slope,Fan.beta]
    ring
  dsimp only
  rw [fanPart,if_pos hn,fanStorage,hc,he,div_div_eq_mul_div,div_div,
    fanMass,if_pos hn,Release.slope,I.rear_fan L hn,Incident.tip,if_pos hn]

theorem signed_fan (ha : 0 ≤ I.a.p) (hn : I.delta L < 0) : thermalRate I L < 0 := by
  rw [thermalRate,if_pos hn,fan_rate_integral I L hn,neg_lt_zero]
  apply mul_pos (Fan.slope_pos _)
  have hq := I.range L
  have ho := (Fan.ordered _ I.v hq hn).1
  have hp : 0 < I.post.p + I.delta L := by
    change 0 < I.a.p + I.d + (I.star L-I.d)
    linarith only [ha,I.star_pos L]
  apply intervalIntegral.integral_pos ho
  · intro s hs
    exact (Fan.pressure_deriv _ _ (Fan.C_pos _ _ hq hs.2)).continuousAt.continuousWithinAt
  · exact fun _ hs => hp.le.trans (Release.fan_pressure_lower _ _ hq hs.2)
  exact ⟨_,⟨ho.le,le_rfl⟩,hp.trans_le (Release.fan_pressure_lower _ _ hq le_rfl)⟩

theorem thermal_sign (ha : 0 ≤ I.a.p) :
    (thermalRate I L < 0 ↔ I.delta L < 0) ∧
    (thermalRate I L = 0 ↔ I.delta L = 0) ∧
    (0 < thermalRate I L ↔ 0 < I.delta L) := by
  rcases lt_trichotomy (I.delta L) 0 with hn|hz|hp
  · have ht := signed_fan I L ha hn
    simp only [ht,hn,ht.ne,hn.ne,not_lt.mpr ht.le,not_lt.mpr hn.le,iff_self,and_self]
  · simp only [thermalRate,hz,lt_self_iff_false,if_false,Fluid.input,I.post.at_zero.1,mul_zero,
      iff_self,and_self]
  have ht : 0 < thermalRate I L := by
    rw [thermalRate,if_neg (not_lt.mpr hp.le),Fluid.input]
    have he : 0 < I.post.p := add_pos_of_nonneg_of_pos ha I.strong
    exact mul_pos (add_pos he (half_pos hp)) (I.post.v_pos hp)
  simp only [ht,hp,ht.ne',hp.ne',not_lt.mpr ht.le,not_lt.mpr hp.le,iff_self,and_self]

theorem matched_wave (hz : I.delta L = 0) :
    fanPart I L = 0 ∧ fanMass I L = 0 ∧ I.reflectHeat L = 0 ∧ thermalRate I L = 0 ∧
    I.velocity L = I.v ∧ I.out L = I.post := by
  refine ⟨if_neg (not_lt.mpr hz.ge),if_neg (not_lt.mpr hz.ge),(I.no_source L hz.le).2,?_,?_,?_⟩
  · rw [thermalRate,if_neg (not_lt.mpr hz.ge),hz,Fluid.input,I.post.at_zero.1,mul_zero]
  · rw [I.speed_shock L hz.ge,hz,I.post.at_zero.1,sub_zero]
  rw [Incident.out,dif_neg (not_lt.mpr hz.ge)]
  exact (congrArg (fun q : {q : ℝ // 0 ≤ q} => I.post.post q.val q.property)
    (show (⟨I.delta L,hz.ge⟩ : {q : ℝ // 0 ≤ q}) = ⟨0,le_rfl⟩ from Subtype.ext hz)).trans
      I.post.at_zero.2.2.2

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.volume_energy
#print axioms Kasumi.Impact.Boundary.compressed_ratio
#print axioms Kasumi.Impact.Boundary.shock_heat
#print axioms Kasumi.Impact.Boundary.echo_heat
#print axioms Kasumi.Impact.Boundary.pressure_ratio
#print axioms Kasumi.Impact.Boundary.fan_energy
#print axioms Kasumi.Impact.Boundary.signed_fan
#print axioms Kasumi.Impact.Boundary.thermal_sign
#print axioms Kasumi.Impact.Boundary.matched_wave
