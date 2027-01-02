import medium_ann_material_power

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

/-! Radial balance per unit angle and axial length. The material label
y is the area swept outwards from the gas face. Thus in material
coordinates the radial stress power through each surface is rate * T. -/
structure Kinematics (b t y : ℝ) : Prop where
  positive : 0 < radius b t y
  area : (radius b t y)^2 = (face b t)^2 + 2*y
  flow : HasDerivAt (fun s => radius b s y) (radial b t (radius b t y)) t
  momentum : HasDerivAt (fun s => radial b s (radius b s y)) (accel b t (radius b t y)) t
  coordinate : HasDerivAt (radius b t) (1 / radius b t y) y
  jacobian :
    let R := radius b 1 y
    let r := radius b t y
    HasDerivAt (fun u => radius b t ((u^2-b^2)/2)) (R/r) R ∧ (R/r)*(r/R)=1

structure LiquidPoint (b t P ρl α μ y : ℝ) : Prop where
  momentum :
    let r := radius b t y
    HasDerivAt (liquidT b t P ρl α μ) (ρl*accel b t r + liquidGap b t μ r/r + α*radial b t r) r
  balance :
    let r := radius b t y
    ∃ c, HasDerivAt (fun s => ρl/2*(radial b s (radius b s y))^2) c t ∧
      HasDerivAt (fun u => rate b t * liquidT b t P ρl α μ (radius b t u))
        (c + drag b t α r + visc b t μ r) y

structure SolidPoint (b t P L ρl ρs α μ G η y : ℝ) : Prop where
  momentum :
    let r := radius b t y
    HasDerivAt (solidT b t P L ρl ρs α μ G η) (ρs*accel b t r + solidGap b t G η r/r) r
  balance :
    let r := radius b t y
    ∃ c, HasDerivAt (fun s => ρs/2*(radial b s (radius b s y))^2 + stored b s G y) c t ∧
      HasDerivAt (fun u => rate b t * solidT b t P L ρl ρs α μ G η (radius b t u))
        (c + visc b t η r) y

structure MaterialLaws (b t P L ρl ρs α μ G η : ℝ) : Prop where
  motion : ∀ y, 0 ≤ y → Kinematics b t y
  liquid : ∀ y ∈ Icc 0 L, LiquidPoint b t P ρl α μ y
  solid : ∀ y, L ≤ y → SolidPoint b t P L ρl ρs α μ G η y
  gasContact : radius b t 0 = face b t ∧ radial b t (face b t) = 2*b*t ∧
    liquidT b t P ρl α μ (face b t) = -P*t^4
  bond : solidT b t P L ρl ρs α μ G η (radius b t L) = liquidT b t P ρl α μ (radius b t L)

theorem radius_zero {b t : ℝ} (hb : 0 < b) (ht : 0 < t) : radius b t 0 = face b t := by
  rw [radius,mul_zero,add_zero,Real.sqrt_sq (face_pos hb ht).le]

theorem material_laws {b t L : ℝ} (hb : 0 < b) (ht : 0 < t) (hL : 0 < L)
    (P ρl ρs α μ G η : ℝ) : MaterialLaws b t P L ρl ρs α μ G η := by
  refine ⟨fun _ hy => ⟨radius_pos hb ht hy,radius_sq b t hy,radius_time hb ht hy,
    radius_accel hb ht hy,radius_label hb ht hy,radial_jacobian hb ht hy⟩,?_,?_,
    ⟨radius_zero hb ht,?_,?_⟩,?_⟩
  · intro y hy
    exact ⟨liquid_momentum b t P ρl α μ (radius_pos hb ht hy.1),
      _,radial_kinetic hb ht hy.1 ρl,liquid_flux hb ht hy.1 P ρl α μ⟩
  · intro y hy
    have h := hL.le.trans hy
    have hz : 0 < (radius b t y)^2-offset b t := by rw [stretch_domain b t h]; positivity
    exact ⟨solid_momentum P L ρl ρs α μ G η (radius_pos hb ht h) hz,
      _,(radial_kinetic hb ht h ρs).add (elastic_power hb ht h G),
      solid_flux hb ht h P L ρl ρs α μ G η⟩
  · rw [radial,rate,face]
    field_simp
    ring
  · simp [liquidT]
  · simp [solidT]

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radius_zero
#print axioms Kasumi.FreeBoundary.Medium.Annulus.material_laws
