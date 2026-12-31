import ImpactSecondCell

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Unit heat capacity for the solid. The pressure-work part of the
internal energy is reversible. The temperature is the remainder and
the only entropy flux is advective. -/

variable (d : Setup) (A : Solid.Material) (v : ℝ) (b : Bool)

def plateEntropy (z : X) := Real.log ((plate d A v b).θ z)

def plateFlux : Current := fun k z => mass (plate d A v b) k z * plateEntropy d A v b z

def plateRate (z : X) := viscosity (plate d A v b) z / (plate d A v b).θ z

def solid (a e : ℝ) (l r : Line) : Tile :=
  cell a e l r b (plateFlux d A v b) (plateRate d A v b) 0

theorem temperature (z : X) (ht : d.start ≤ z 0) : 0 < (plate d A v b).θ z :=
  add_pos_of_pos_of_nonneg A.warm (mul_nonneg (solid_pos d).le (sub_nonneg.mpr ht))

theorem entropy_smooth (z : X) (ht : d.start ≤ z 0) :
    ContDiffAt ℝ 1 (plateEntropy d A v b) z := by
  have h : ContDiff ℝ 1 (plate d A v b).θ :=
    contDiff_const.add (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Slot)).sub contDiff_const))
  exact h.contDiffAt.log (temperature d A v b z ht).ne'

theorem plate_smooth_at (z : X) (ht : d.start ≤ z 0) (k : Slot) :
    ContDiffAt ℝ 1 (plateFlux d A v b k) z :=
  (plate_smooth d A v b .density k).contDiffAt.mul (entropy_smooth d A v b z ht)

theorem plate_rate_eq (z : X) :
    plateRate d A v b z = (plate d A v b).ρ z * solidRate d / (plate d A v b).θ z := by
  rw [plateRate,plate_loss]
  rfl

theorem plate_rate_pos {v : ℝ} (hv : v < A.c) (z : X) (ht : d.start ≤ z 0) :
    0 < plateRate d A v b z := by
  rw [plate_rate_eq]
  exact div_pos (mul_pos (plate_density d A hv b z) (solid_pos d)) (temperature d A v b z ht)

theorem plate_divergence (z : X) (ht : d.start ≤ z 0) :
    divergence (plateFlux d A v b) z = plateRate d A v b z := by
  have hp (k : Slot) := (plate_smooth_at d A v b z ht k).differentiableAt le_rfl
  have hs (j : Axis) : dx j.succ (plateFlux d A v b j.succ) z = 0 := by
    refine plate_stationary (hp _) ?_
    intro s
    simp only [plateFlux,mass,Fin.cases_succ]
    fin_cases j <;> simp +decide [plateEntropy,plate,axial,y,ray,basis,Pi.single_apply]
  have hθ : HasDerivAt (fun s => (plate d A v b).θ (ray 0 z s)) (solidRate d) 0 := by
    simpa only [basis,Pi.single_eq_same,mul_one] using
      ((((film_coord z 0 0).sub_const d.start).const_mul (solidRate d)).const_add A.e)
  have hlog := hθ.log (by rw [ray_zero]; exact (temperature d A v b z ht).ne')
  rw [divergence,Fin.sum_univ_succ,plate_rate_eq]
  simp only [hs,Finset.sum_const_zero,add_zero]
  apply (along (hp 0) 0).unique
  rw [mul_div_assoc]
  simpa only [ray_zero,plateFlux,plateEntropy,mass,Fin.cases_zero,mul_one] using
    hlog.const_mul (A.ρ / Solid.stretchRatio A v)

theorem plate_through (s : ℝ) (z : X) :
    through (plateFlux d A v b) s z =
      through (mass (plate d A v b)) s z * plateEntropy d A v b z := by
  simp only [through,plateFlux,sub_mul,mul_assoc]

theorem solid_wall (a e : ℝ) {m : Line} (h : m.s = v) (φ : Scalar) :
    faceAt a e φ m (plateFlux d A v b) = 0 := by
  apply face_off
  intro z
  rw [plate_through,h,mass_flux]
  change (_ * (v-v)) * _ = _
  rw [sub_self,mul_zero,zero_mul]

theorem solid_wave {v : ℝ} (hv : v < A.c) (a e : ℝ) {m : Line} (h : m.s = A.c)
    (φ : Scalar) :
    faceAt a e φ m (plateFlux d A 0 b) - faceAt a e φ m (plateFlux d A v b) = 0 := by
  apply face_match
  intro z
  rw [plate_through,plate_through,h,plate_mass_flux d A A.speed,plate_mass_flux d A hv]
  rfl

theorem solid_law {a e v : ℝ} {l r : Line} (ha : a < e) (ho : Ordered a e l r)
    (hv : v < A.c) (ht : d.start ≤ a) {φ : Scalar} (hp : ContDiff ℝ 1 φ) :
    Law φ b a e l r (solid d A v b a e l r) (faceAt a e φ l (plateFlux d A v b))
      (faceAt a e φ r (plateFlux d A v b)) 0 := by
  refine cell_law ha ho hp (fun z hz => plate_smooth_at d A v b z (ht.trans hz.1.1))
    (fun z hz => plate_divergence d A v b z (ht.trans hz.1.1))
    (fun z hz => (plate_rate_pos d A b hv z (ht.trans hz.1.1)).le)
    (fun _ _ => le_rfl) ?_
  apply transverse_off
  intro z
  rw [plateFlux,(plate_transverse d A v b z).1,zero_mul]

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.temperature
#print axioms Kasumi.Impact.Film.Second.entropy_smooth
#print axioms Kasumi.Impact.Film.Second.plate_smooth_at
#print axioms Kasumi.Impact.Film.Second.plate_rate_eq
#print axioms Kasumi.Impact.Film.Second.plate_rate_pos
#print axioms Kasumi.Impact.Film.Second.plate_divergence
#print axioms Kasumi.Impact.Film.Second.plate_through
#print axioms Kasumi.Impact.Film.Second.solid_wall
#print axioms Kasumi.Impact.Film.Second.solid_wave
#print axioms Kasumi.Impact.Film.Second.solid_law
