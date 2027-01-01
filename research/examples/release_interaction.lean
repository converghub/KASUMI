import release_arrival
import release_rarefaction

/-! Two time coordinates avoid any time interpolation at the impact.
Solid fronts run in absolute time. The transmitted shock and reflected
simple wave are integrated in elapsed time since the water shock arrived. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def afterPair (b : Branch) (w : Mix) (z : Probe) (s : ℝ) :=
  pairing w z (gasWaves b edge) s + fanPair b edge w z s +
    pairing w z (solidWaves b) (hit b+s)

theorem previous (b : Branch) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (hit b)) :
    ordered t edge (pattern b edge) ∧ StrictMono (place gasState (pattern b edge) t) ∧
    ∀ w z, (∫ τ in (0:ℝ)..t, rate w z (pattern b edge) τ) =
      pairing w z (pattern b edge) t - pairing w z (start edge) 0 := by
  refine ⟨time_order b ht,increasing (connected b edge) (time_order b ht),?_⟩
  intro w z
  rw [weak_interval w z (compatible b edge)]
  exact congrArg (fun x => pairing w z (pattern b edge) t - x)
    (common_trace b edge (value w) (fun x => ∫ y in x..z.upper, z.φ y))

theorem impact_trace (b : Branch) (w : Mix) (z : Probe) :
    pairing w z (pattern b edge) (hit b) = afterPair b w z 0 := by
  have h₁ : point (back b) (hit b) = edge :=
    (zero_add _).trans (arrival b).2
  have h₂ : point (surface edge) (hit b) = edge := by simp [surface,contact,point]
  have h₃ : point (gasShock b edge) 0 = edge := by simp [gasShock,reflected,point]
  have h₄ : point (gasContact b edge) 0 = edge := by simp [gasContact,contact,point]
  have h₅ : (surface edge).r = (back b).l := rfl
  have h₆ : (surface edge).l = (gasShock b edge).l := rfl
  rw [afterPair,fan_start,add_zero]
  change pairing w z (surface edge :: back b :: solidWaves b) _ = _
  simp only [pairing,gasWaves,jumpTest,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    h₁,h₂,h₃,h₄,h₅,h₆,(endpoints b edge).1]
  ring

theorem transmitted_order (b : Branch) {s : ℝ} (hs : s ∈ Icc 0 (1-hit b)) :
    ordered s (point (gasShock b edge) s) (gasWaves b edge) ∧
    (∀ r ∈ Icc (lo b) (hi b), edge ≤ edge + soundRay r*s ∧ edge + soundRay r*s < 0) ∧
    ordered (hit b+s) 0 (solidWaves b) := by
  have hh := (arrival b).1.1
  have ht : hit b+s ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hh,hs.1],by linarith only [hs.2]⟩
  have hb := (arrangement b (le_refl (-1:ℝ)) ht).2.2
  have he : point (interface b) (hit b+s) = 0 := by simp [interface,contact,point]
  refine ⟨⟨le_rfl,?_,trivial⟩,?_,⟨he.ge,hb.2⟩⟩
  · have hg := (gas_valid b edge).2.2
    have hk : point (gasContact b edge) s = edge := by simp [gasContact,contact,point]
    rw [hk,point]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hg.le hs.1)
  · intro r hr
    have hk := fan_bound b hr
    refine ⟨le_add_of_nonneg_right (mul_nonneg hk.1.le hs.1),?_⟩
    unfold edge
    linarith only [hh,hs.2,mul_le_mul_of_nonneg_right hk.2.le hs.1]

theorem transmitted_balance (b : Branch) (w : Mix) (z : Probe)
    {s : ℝ} (hs : s ∈ Icc 0 (1-hit b)) :
    (∫ τ in (0:ℝ)..hit b, rate w z (pattern b edge) τ) +
    (∫ τ in (0:ℝ)..s, rate w z (gasWaves b edge) τ + fanRate b edge w z τ) +
    (∫ τ in hit b..(hit b+s), rate w z (solidWaves b) τ) =
      afterPair b w z s - pairing w z (start edge) 0 := by
  have ht : hit b ∈ Icc (0:ℝ) (hit b) := ⟨by linarith only [(arrival b).1.1],le_rfl⟩
  have hi : IntervalIntegrable (fanRate b edge w z) MeasureTheory.volume 0 s :=
    ray_integrable (lo_spec b).1.2.le hs.1
      (show Continuous (fluxSlope w (offset b)) by unfold fluxSlope; fun_prop).continuousOn
      (show Continuous soundRay by unfold soundRay; fun_prop).continuousOn _ _
  rw [(previous b ht).2.2 w z,impact_trace,
    intervalIntegral.integral_add ((rate_cont w z _).intervalIntegrable _ _) hi,
    weak_interval w z (gas_valid b edge).1,fan_law b edge w z hs.1,
    weak_interval w z (solid_valid b)]
  unfold afterPair
  rw [add_zero]
  ring

/-- Stretch reconstructed from the same continuum of jumps that occurs
in the weak equation. At the gas–liquid contact the solid fronts make
zero contribution. -/
def newPlace (b : Branch) (s X : ℝ) := place gasState (gasWaves b edge) s X +
  (∫ r in lo b..hi b, -2/r^3 * ramp X (edge+soundRay r*s)) +
  weighted stretch (ramp X) (solidWaves b) (hit b+s)

def surfacePath (b : Branch) (t : ℝ) :=
  if t ≤ hit b then place gasState (pattern b edge) t edge else newPlace b (t-hit b) edge

theorem zero_width {t g X : ℝ} {fs : List Front} (ho : ordered t g fs) (hx : X ≤ g) :
    weighted stretch (ramp X) fs t = 0 := by
  induction fs generalizing g with
  | nil => rfl
  | cons f fs ih =>
    rw [ordered] at ho
    change _ * ramp X (point f t) + weighted stretch (ramp X) fs t = 0
    rw [ramp_off (hx.trans ho.1),mul_zero,ih ho.2 (hx.trans ho.1),zero_add]

theorem surface_motion (b : Branch) {s : ℝ} (hs : s ∈ Icc 0 (1-hit b)) :
    newPlace b s edge = surfaceAt b (hit b+s) := by
  obtain ⟨_,hr,ho⟩ := transmitted_order b hs
  have hf : (∫ r in lo b..hi b, -2/r^3 * ramp edge (edge+soundRay r*s)) = 0 := by
    rw [intervalIntegral.integral_of_le (lo_spec b).1.2.le]
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro r h
    rw [ramp_off (hr r (Ioc_subset_Icc_self h)).1,mul_zero]
  have hp : 1 < (lo b)^4 := one_lt_pow₀ (lo_spec b).1.1 (by norm_num)
  obtain ⟨hv,hv',_⟩ := rankine_hugoniot air le_rfl hp
  rw [J_base] at hv'
  have ht := add_le_of_nonpos_right (a := edge)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) hs.1)
  rw [newPlace,hf,zero_width ho (by norm_num [edge] : edge ≤ 0),surfaceAt,
    add_sub_cancel_left,max_eq_left hs.1]
  simp only [place,gasState,gasWaves,gasShock,gasContact,reflected,contact,weighted,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,stretch,J_base,point,
    zero_mul,add_zero,ramp_on ht,ramp_off (le_refl edge),mul_zero,surfaceU]
  linear_combination -s * hv'

theorem surface_reconstruction (b : Branch) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    surfacePath b t = surfaceAt b t := by
  unfold surfacePath
  split
  · next h =>
    rw [place,zero_width (time_order b ⟨ht.1,h⟩) le_rfl,surfaceAt,
      max_eq_right (sub_nonpos.mpr h)]
    simp [gasState,stretch,J_base]
  · next h =>
    have hs : t-hit b ∈ Icc 0 (1-hit b) := ⟨by linarith,by linarith only [ht.2]⟩
    rw [surface_motion b hs,add_sub_cancel]

end Kasumi.Release
end
#print axioms Kasumi.Release.previous
#print axioms Kasumi.Release.impact_trace
#print axioms Kasumi.Release.transmitted_order
#print axioms Kasumi.Release.transmitted_balance
#print axioms Kasumi.Release.zero_width
#print axioms Kasumi.Release.surface_motion
#print axioms Kasumi.Release.surface_reconstruction
