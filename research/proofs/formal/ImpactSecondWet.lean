import ImpactSecondCell

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Fourier entropy current and the slip interface. Each trace carries
one half of the joint production. The same test value at the join
therefore gives the full interfacial slip power divided by temperature. -/

variable (d : Setup) (A : Fluid) (u : ℝ) (b i : Bool)

def share := A.ρ * jointRate d / (3 * baseTemp A)

def jointSource (a e : ℝ) (l r : Line) (ψ : Scalar) :=
  share d A * seamArea a e (fun _ => ψ) l r

def liquid (a e : ℝ) (l r : Line) : Tile :=
  cell a e l r b (wetEntropyFlux d A u b i) (wetProduction d A u b i)
    (jointSource d A a e l r)

theorem share_pos : 0 < share d A :=
  div_pos (mul_pos A.density (joint_pos d)) (mul_pos (by norm_num) (baseTemp_pos A))

theorem share_flux (z : X) :
    sign b * wetEntropyFlux d A u b i 2 (lip b z) = share d A := by
  rw [lip_entropy,share]
  cases b <;> simp [sign,neg_div]

theorem share_jump (z : X) :
    share d A + share d A = Contact.slip (joint d A u i z) / (3 * baseTemp A) := by
  rw [←(joint_entropy d A u i z).1,←share_flux d A u true i z]
  have eqn := share_flux d A u false i z
  have e := share_flux d A u true i z
  simp [sign] at eqn e ⊢
  linear_combination e - eqn

theorem joint_total (a e : ℝ) (l r : Line) {φ : Bool → Scalar} (hc : Joined φ) :
    jointSource d A a e l r (φ false ∘ lip false) +
    jointSource d A a e l r (φ true ∘ lip true) =
      ∫ p in footprint a e, let z := chart l r ((2 : Slot).insertNth 1 p)
        width l r (p 0) * φ false z * (Contact.slip (joint d A u i z) / (3 * baseTemp A)) := by
  have h : φ true ∘ lip true = φ false ∘ lip false := funext fun z => (hc z).symm
  rw [h,jointSource,←add_mul,seamArea,←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  let z := chart l r ((2 : Slot).insertNth 1 p)
  change _ * (width l r (p 0) * φ false z) =
    width l r (p 0) * φ false z * (Contact.slip (joint d A u i z) / (3 * baseTemp A))
  rw [share_jump d A u i z,mul_comm]

theorem signed_side (a e : ℝ) (l r : Line) (φ : Scalar) :
    sign b * side a e l r (test φ (wetEntropyFlux d A u b i)) 2 (if b then 0 else 1) =
      jointSource d A a e l r (φ ∘ lip b) := by
  rw [side_integral (C := wetEntropyFlux d A u b i) (b := b)
    (f := fun z => wetEntropyFlux d A u b i 2 (lip b z)) (fun _ => rfl),
    jointSource,seamArea,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  let z := chart l r ((2 : Slot).insertNth 1 p)
  change sign b * (width l r (p 0) * (φ (lip b z) * wetEntropyFlux d A u b i 2 (lip b z))) =
    share d A * (width l r (p 0) * φ (lip b z))
  rw [←share_flux d A u b i z]
  ring

theorem wet_smooth_at (z : X) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) (k : Slot) :
    ContDiffAt ℝ 1 (wetEntropyFlux d A u b i k) z := by
  have hs : ContDiffAt ℝ 1 (wetEntropy A b) z :=
    (contDiffAt_const.div (factor_smooth b).contDiffAt (factor_pos b z hz).ne').mul
      contDiffAt_const
  have hq : ContDiff ℝ 1 (fun x => (wet d A u b i).q x 1) :=
    (contDiff_const (c := A.ρ)).mul (flux_smooth d b)
  rw [wet_entropy_current]
  refine ((wet_smooth d A u b i .density k).contDiffAt.mul hs).add ?_
  by_cases h : k = 2
  · simp only [h,if_true]
    exact hq.contDiffAt.div (wet_temp_smooth d A u b i).contDiffAt (wet_temp_pos d A u b i z hz).ne'
  simp only [if_neg h]
  exact contDiffAt_const

theorem liquid_wall (a e : ℝ) {m : Line} (h : m.s = u) (φ : Scalar) :
    faceAt a e φ m (wetEntropyFlux d A u b i) = 0 := by
  apply face_off
  intro z
  rw [wet_entropy_through,h,mass_flux]
  change (A.ρ * (u-u)) * _ = _
  rw [sub_self,mul_zero,zero_mul]

theorem liquid_law {a e : ℝ} {l r : Line} (ha : a < e) (ho : Ordered a e l r)
    {φ : Scalar} (hp : ContDiff ℝ 1 φ) :
    Law φ b a e l r (liquid d A u b i a e l r) (faceAt a e φ l (wetEntropyFlux d A u b i))
      (faceAt a e φ r (wetEntropyFlux d A u b i)) 0 :=
  cell_law ha ho hp (fun z hz => wet_smooth_at d A u b i z hz.2.2.1)
    (fun z hz => wet_entropy_rate d A u b i z hz.2.2.1)
    (fun z hz => (wet_production_pos d A u b i z hz.2.2.1).le)
    (fun _ h => mul_nonneg (share_pos d A).le (area_nonneg ho h))
    (signed_side d A u b i a e l r _)

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.share_pos
#print axioms Kasumi.Impact.Film.Second.share_flux
#print axioms Kasumi.Impact.Film.Second.share_jump
#print axioms Kasumi.Impact.Film.Second.joint_total
#print axioms Kasumi.Impact.Film.Second.signed_side
#print axioms Kasumi.Impact.Film.Second.wet_smooth_at
#print axioms Kasumi.Impact.Film.Second.liquid_wall
#print axioms Kasumi.Impact.Film.Second.liquid_law
