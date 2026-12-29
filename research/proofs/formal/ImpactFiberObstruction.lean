import ImpactFiberWindow

/-! Sharp criterion within one acoustic polarization. For axial
displacements with transverse wave normal the deformation preserves
volume along the entire rank-one line. No bulk modulus can remove the
loss of strong ellipticity once the shear reaches twice J squared. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled PhaseAffine CrystalStability

def planeNormal (p q : ℝ) : Vec := ![0,p,q]

theorem plane_volume (J G p q t : ℝ) :
    jac (variation (tilt J G) bendAxis (planeNormal p q) t) = J := by
  simp [jac,Matrix.det_fin_three,variation,outer,tilt,bendAxis,planeNormal]

theorem plane_jac_rate (J G p q : ℝ) :
    jacRate (tilt J G) bendAxis (planeNormal p q) = 0 := by
  have he := plane_volume J G p q 1
  rw [affine_jacobian,tilt_jac,one_mul] at he
  exact add_eq_left.mp he

theorem plane_metric (J G p q : ℝ) :
    crossRate (tilt J G) bendAxis (planeNormal p q) =
      ![![0,J*p,J*q],![J*p,0,0],![J*q,0,0]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossRate,pulled,tilt,bendAxis,planeNormal,Fin.sum_univ_three]

theorem plane_tangent (J G p q : ℝ) :
    tangent J G bendAxis (planeNormal p q) =
      ![![0,J*p,J*q],![J*p,0,0],![J*q,0,0]] := by
  have h : targetRate J G 0 0 = 0 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [targetRate]
  simp [tangent,plane_metric,plane_jac_rate,h]

variable (f : Fluid) {h : ℝ} (hh : 0 < h)

theorem plane_curvature (k G : ℝ) {J : ℝ} (hJ : 0 < J) (p q : ℝ) :
    deriv (deriv (rankLine f hh k J G bendAxis (planeNormal p q) 0)) 0 =
      k/2 * ((2*J^2 + G) * (p+q)^2 + (2*J^2 - G) * (p-q)^2) := by
  rw [(rank_second f hh k G hJ bendAxis (planeNormal p q) 0).deriv]
  simp only [fiberForm,plane_metric,plane_tangent,plane_jac_rate]
  simp [thermalSquare,contract,dot,bendAxis,planeNormal,Fin.sum_univ_three]
  ring

theorem plane_positive_iff {k J G : ℝ} (hk : 0 < k) (hJ : 0 < J) :
    (∀ p q : ℝ, p ≠ 0 ∨ q ≠ 0 →
      0 < deriv (deriv (rankLine f hh k J G bendAxis (planeNormal p q) 0)) 0) ↔
    |G| < 2*J^2 := by
  simp only [plane_curvature f hh k G hJ]
  constructor
  · intro hp
    have h₁ := (pos_of_mul_pos_right (hp 1 1 (Or.inl one_ne_zero)) (half_pos hk).le)
    have h₂ := (pos_of_mul_pos_right (hp 1 (-1) (Or.inl one_ne_zero)) (half_pos hk).le)
    exact abs_lt.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩
  intro hg p q hne
  obtain ⟨hl,hu⟩ := abs_lt.mp hg
  have hx : 0 < 2 * J^2 + G := by linarith only [hl]
  have hy := sub_pos.mpr hu
  apply mul_pos (half_pos hk)
  by_cases hs : p + q = 0
  · have hd : p - q ≠ 0 := by
      intro he
      exact hne.elim (fun hp => hp (by linarith only [hs,he]))
        (fun hq => hq (by linarith only [hs,he]))
    exact add_pos_of_nonneg_of_pos (mul_nonneg hx.le (sq_nonneg _))
      (mul_pos hy (sq_pos_of_ne_zero hd))
  exact add_pos_of_pos_of_nonneg (mul_pos hx (sq_pos_of_ne_zero hs))
    (mul_nonneg hy.le (sq_nonneg _))

theorem solid_necessary (d : Drive) {J u : ℝ} (hJ : 0 < J) {x : X} {hy : x 2 < 2}
    (hs : SolidStrong d f u J (f.ρ * J) x hy) : |angle d x| < 2*J^2 := by
  apply (plane_positive_iff f (factor_pos true x hy) d.stiffness hJ).mp
  intro p q hne
  have ha : bendAxis ≠ 0 := by
    intro he
    simpa [bendAxis] using congrFun he 0
  have hb : planeNormal p q ≠ 0 := by
    intro he
    exact hne.elim (fun hp => hp (congrFun he 1)) (fun hq => hq (congrFun he 2))
  exact hs true _ _ 0 (Or.inl ⟨ha,hb⟩)

theorem compression_obstruction (d : Drive) {δ : ℝ} (hd : 0 < δ)
    {x : X} (hy : x 2 < 2) (hg : 2*((f.r δ)⁻¹)^2 ≤ |angle d x|) (v : ℝ) :
    ¬ SolidStrong d (f.post δ hd.le) v (f.r δ)⁻¹ f.ρ x hy := by
  intro hs
  have hr : (f.post δ hd.le).ρ * (f.r δ)⁻¹ = f.ρ := by
    change f.ρ * f.r δ * (f.r δ)⁻¹ = f.ρ
    rw [mul_assoc,mul_inv_cancel₀ (f.r_pos hd.le).ne',mul_one]
  rw [←hr] at hs
  exact (not_lt_of_ge hg) (solid_necessary _ d (inv_pos.mpr (f.r_pos hd.le)) hs)

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.plane_volume
#print axioms Kasumi.Impact.Atlas.Rail.plane_jac_rate
#print axioms Kasumi.Impact.Atlas.Rail.plane_metric
#print axioms Kasumi.Impact.Atlas.Rail.plane_tangent
#print axioms Kasumi.Impact.Atlas.Rail.plane_curvature
#print axioms Kasumi.Impact.Atlas.Rail.plane_positive_iff
#print axioms Kasumi.Impact.Atlas.Rail.solid_necessary
#print axioms Kasumi.Impact.Atlas.Rail.compression_obstruction
