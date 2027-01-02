import medium_ann_inverse_det

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus

/-! Six mechanical measurements suffice when geometry, radial kinematics,
densities and the shear modulus are supplied. The gauge pressure is absent
from the inverse. Stress taps measure total signed normal traction. -/

structure Taps where
  inner : ℝ
  middle : ℝ
  bond : ℝ
  outer : ℝ
  force : ℝ
  slip : ℝ

structure Dissipation where
  darcy : ℝ
  liquid : ℝ
  solid : ℝ
  sleeve : ℝ

def observe (b t P L A ρl ρs α μ G η β s : ℝ) : Taps :=
  let f := liquidT b t P ρl α μ
  let g := solidT b t P L ρl ρs α μ G η
  ⟨f (face b t), f (radius b t (L/2)), f (radius b t L),
    g (radius b t (L+A)), β*s, s⟩

def inertial (b t ρ i j : ℝ) :=
  primitive b t ρ 0 0 j - primitive b t ρ 0 0 i

def contrast (a b x y d : ℝ) := (a * x - b * y) / d

def fitBands (H q m u v x y z γ s : ℝ) : Dissipation :=
  let D := tapDet H q m u
  ⟨contrast (viscWeight H q m) (viscWeight H m u) y x D,
    contrast (darcyWeight H m u) (darcyWeight H q m) x y D,
    z / viscWeight H u v, γ / s⟩

def recoverTaps (b t L A ρl ρs G : ℝ) (p : Taps) : Dissipation :=
  let q := face b t
  let m := radius b t (L/2)
  let u := radius b t L
  let v := radius b t (L+A)
  fitBands (rate b t) q m u v
    (p.middle - p.inner - inertial b t ρl q m)
    (p.bond - p.middle - inertial b t ρl m u)
    (p.outer - p.bond - inertial b t ρs u v - (potential b t G v - potential b t G u))
    p.force p.slip

theorem liquid_contrast (b t P ρl α μ i j : ℝ) :
    liquidT b t P ρl α μ j - liquidT b t P ρl α μ i - inertial b t ρl i j =
      α * darcyWeight (rate b t) i j + μ * viscWeight (rate b t) i j := by
  unfold liquidT inertial primitive darcyWeight viscWeight
  ring

theorem solid_contrast (b t P L ρl ρs α μ G η v : ℝ) :
    let u := radius b t L
    solidT b t P L ρl ρs α μ G η v - liquidT b t P ρl α μ u -
      inertial b t ρs u v - (potential b t G v - potential b t G u) =
      η * viscWeight (rate b t) u v := by
  dsimp only [solidT, inertial, primitive, viscWeight]
  ring

theorem fit_bands_exact {H q m u v s : ℝ} (hD : 0 < tapDet H q m u)
    (hV : 0 < viscWeight H u v) (hs : 0 < s) (α μ η β : ℝ) :
    fitBands H q m u v
      (α * darcyWeight H q m + μ * viscWeight H q m)
      (α * darcyWeight H m u + μ * viscWeight H m u)
      (η * viscWeight H u v) (β*s) s = ⟨α,μ,η,β⟩ := by
  dsimp only [fitBands, contrast]
  congr 1
  · apply (div_eq_iff hD.ne').mpr
    unfold tapDet
    ring
  · apply (div_eq_iff hD.ne').mpr
    unfold tapDet
    ring
  · exact mul_div_cancel_right₀ _ hV.ne'
  · exact mul_div_cancel_right₀ _ hs.ne'

theorem recover_exact {b t L A s : ℝ} (hb : 0 < b) (ht : 0 < t) (hL : 0 < L)
    (hA : 0 < A) (hs : 0 < s) (P ρl ρs α μ G η β : ℝ) :
    recoverTaps b t L A ρl ρs G (observe b t P L A ρl ρs α μ G η β s) = ⟨α,μ,η,β⟩ := by
  obtain ⟨hH,hq,hm,hu,hv⟩ := ordered_taps hb ht hL hA
  dsimp only [recoverTaps, observe]
  rw [liquid_contrast, liquid_contrast, solid_contrast]
  exact fit_bands_exact (tap_det_pos hH hq hm hu)
    (tap_band hH ((hq.trans hm).trans hu) hv).2.1 hs α μ η β

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.liquid_contrast
#print axioms Kasumi.FreeBoundary.Medium.Annulus.solid_contrast
#print axioms Kasumi.FreeBoundary.Medium.Annulus.fit_bands_exact
#print axioms Kasumi.FreeBoundary.Medium.Annulus.recover_exact
