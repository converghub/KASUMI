import ImpactCylinderRimDecoder

/-! Deterministic error bars for each channel and every signed mixture.
All the effects of shared measurements are retained before taking absolutes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def sensitivity (p : ℝ) (w : Channels) : Channels := fun j => ∑ i, w i * heatWeights p i j
def noiseCost (p : ℝ) (w d : Channels) := ∑ j, |sensitivity p w j| * d j

theorem recover_sub (p : ℝ) (x y : Channels) :
    recoverHeat p (x-y) = recoverHeat p x - recoverHeat p y := by
  funext k
  simp only [recoverHeat,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem dual_heat (p : ℝ) (w x : Channels) :
    ∑ i, w i * recoverHeat p x i = ∑ j, sensitivity p w j * x j := by
  simp only [recoverHeat,sensitivity,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

variable {p ε : ℝ} (hp : 0 < p) {s d : Channels} {r c} {a b T : ℝ}

theorem noisy_components (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k)
    (he : ∀ k, |s k - capture p hp r f c v T a b k| ≤ ε) (j : Fin 5) :
    |recoverHeat p s j - Flow.heats (flight r f c v) (traction r f c v)
      (Control.unit (window r c v T a b)) j| ≤ amplification p j * ε := by
  rw [← five_recovered f v hp hD hb hT ht]
  change |(recoverHeat p s - recoverHeat p (capture p hp r f c v T a b)) j| ≤ _
  rw [← recover_sub,←weight_norm j hp,recoverHeat,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)

theorem noisy_dual (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k)
    (he : ∀ k, |s k - capture p hp r f c v T a b k| ≤ d k) (w : Channels) :
    |∑ i, w i * (recoverHeat p s i - physicalChannels (report r f c v T a b) i)| ≤
      noiseCost p w d := by
  have hz : recoverHeat p (capture p hp r f c v T a b) =
      physicalChannels (report r f c v T a b) := by
    rw [measured_heats f v hp hD hb hT ht,heat_inverse _ hp.ne']
  rw [← hz]
  change |∑ i, w i * (recoverHeat p s - recoverHeat p (capture p hp r f c v T a b)) i| ≤ _
  rw [← recover_sub,dual_heat,noiseCost]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.recover_sub
#print axioms Kasumi.Impact.Atlas.Cylinder.dual_heat
#print axioms Kasumi.Impact.Atlas.Cylinder.noisy_components
#print axioms Kasumi.Impact.Atlas.Cylinder.noisy_dual
