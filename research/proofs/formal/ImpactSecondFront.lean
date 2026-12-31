import ImpactSecondWet

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Entropy production measures on liquid shock faces. The test is
weighted by the reciprocal transverse temperature factor, whose
positivity and regularity are required only on the physical strip. -/

def scaled (b : Bool) (φ : Scalar) : Scalar := fun z => φ z / factor b z

variable {φ : Scalar} (d : Setup) (A : Fluid) (u : ℝ) (b i : Bool)
  (a e : ℝ) (m : Line)

theorem scaled_span {φ : Scalar} (hp : ∀ z, 0 ≤ φ z) : 0 ≤ span a e m (scaled b φ) := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (footprint a e) from measurableSet_Icc)]
    with p h
  exact div_nonneg (hp _) (factor_pos b (location m p) ((footprint_iff _).mp h).2.1).le

theorem liquid_trace (hp : ContDiff ℝ 1 φ) :
    IntegrableOn (fun p => through (test φ (wetEntropyFlux d A u b i)) m.s (location m p))
      (footprint a e) volume := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro p h
  have hc (k : Slot) : ContinuousAt (test φ (wetEntropyFlux d A u b i) k) (location m p) :=
    hp.continuous.continuousAt.mul (wet_smooth_at d A u b i _ ((footprint_iff _).mp h).2.1 k).continuousAt
  exact ((hc 1).sub (continuousAt_const.mul (hc 0))).comp
    (location_cont m).continuousAt |>.continuousWithinAt

theorem liquid_front {B U V : Fluid} {x y r : ℝ} (hp : ContDiff ℝ 1 φ)
    (hj : ∀ z : X, z 2 ∈ Set.Icc (0 : ℝ) 1 →
      through (wetEntropyFlux d V y b i) m.s z - through (wetEntropyFlux d U x b i) m.s z =
        B.Z r * effCv B b z * B.σ r) :
    faceAt a e φ m (wetEntropyFlux d V y b i) - faceAt a e φ m (wetEntropyFlux d U x b i) =
      span a e m (scaled b φ) * B.production r := by
  unfold faceAt face span
  rw [←integral_sub (liquid_trace d V y b i a e m hp) (liquid_trace d U x b i a e m hp),
    ←integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (footprint a e) from measurableSet_Icc)]
    with p h
  rw [through_test,through_test,←mul_sub,hj _ ((footprint_iff _).mp h).2.1]
  unfold scaled Fluid.production effCv
  ring

theorem liquid_forward {x : ℝ} (hx : 0 < x) (hm : m.s = A.s x) (hp : ContDiff ℝ 1 φ) :
    faceAt a e φ m (wetEntropyFlux d A 0 b i) -
    faceAt a e φ m (wetEntropyFlux d (A.post x hx.le) (A.v x) b i) =
      span a e m (scaled b φ) * A.production x := by
  apply liquid_front d b i a e m hp
  intro z hz
  rw [hm]
  exact (wet_right_entropy d A hx b i z hz).1

theorem liquid_reverse {x : ℝ} (hx : 0 < x) (hm : m.s = u - A.s x) (hp : ContDiff ℝ 1 φ) :
    faceAt a e φ m (wetEntropyFlux d (A.post x hx.le) (u-A.v x) b i) -
    faceAt a e φ m (wetEntropyFlux d A u b i) =
      span a e m (scaled b φ) * A.production x := by
  apply liquid_front d b i a e m hp
  intro z hz
  rw [hm]
  exact (wet_left_entropy d A hx u b i z hz).1

theorem reverse_jump (S : Stack) (h : 0 < S.water.delta S.load) (hp : ContDiff ℝ 1 φ) :
    faceAt a e φ (reverseLine S) (wetEntropyFlux d (S.water.out S.load) S.speed b i) -
    faceAt a e φ (reverseLine S) (wetEntropyFlux d S.water.post S.water.v b i) =
      span a e (path S.depth S.arrive (S.water.tip S.load)) (scaled b φ) *
        S.water.reflectEntropy S.load := by
  rw [Stack.speed,S.water.speed_shock S.load h.le,Incident.out,dif_neg (not_lt.mpr h.le),
    Incident.reflectEntropy,Incident.tip,if_neg (not_lt.mpr h.le),reverseLine,
    Incident.rear,Incident.rise,max_eq_right h.le]
  exact liquid_reverse d _ _ b i a e _ h rfl hp

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.scaled_span
#print axioms Kasumi.Impact.Film.Second.liquid_trace
#print axioms Kasumi.Impact.Film.Second.liquid_front
#print axioms Kasumi.Impact.Film.Second.liquid_forward
#print axioms Kasumi.Impact.Film.Second.liquid_reverse
#print axioms Kasumi.Impact.Film.Second.reverse_jump
