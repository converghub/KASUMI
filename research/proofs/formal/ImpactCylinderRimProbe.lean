import ImpactCylinderRimPower
import ImpactCylinderRimEntropy

/-! One nonnegative test detects capillary momentum and work, every heat
channel and both physical entropy fluxes. The energy carried by the two
films is checked against the integrated bulk energy, with its sign. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

theorem chamber_inside {T : ℝ} (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    chamber r c v T ⊆ strip r c v :=
  preimage_mono (Rim.sample hT ht).inside

theorem lab_reading {φ : Scalar} (hp : Test φ) (hn : 0 ≤ φ) (hs : tsupport φ ⊆ strip r c v)
    (hc : Rail.criticalSlip r ≤ r.d.V) (t z : ℝ) (hj : 0 < φ (seam r v t z)) :
    let q := flight r f c v
    let J := traction r f c v
    Flow.observed q φ - Flow.work q J φ = ∑ l, Flow.heats q J φ l ∧
      (∀ l, 0 < Flow.heats q J φ l) ∧
      (∀ k, (∫ x, Wedge.work φ (entropyFlux r f c v k) x) < 0) ∧
      (∫ x, Wedge.work φ (mixtureFlux r f c v) x) < 0 := by
  let ψ := φ ∘ Boost.pull (-v)
  have hk : tsupport ψ ⊆ Rim.domain r c := by
    rw [strip] at hs
    have he := preimage_mono (f := Boost.pull (-v)) hs
    rw [Boost.preimage_cancel] at he
    rwa [show ψ = _ by rfl,Boost.probe_tsupport]
  have hψ : Test ψ := Boost.probe_test _ hp
  have hm : 0 ≤ ψ := fun x => hn (Boost.pull (-v) x)
  have ht (k : Bool) := Rim.entropy_strict r f c k hc hψ hm hk t z hj
  have he := Rim.intersection (r := r) (f := f) (c := c)
    hψ hm ((subset_tsupport ψ).trans hk) t z hj
  dsimp only [flight,traction]
  rw [← Boost.probe_cancel v φ]
  simp only [Boost.observed_mesh _ (spatial r f c),Boost.work_mesh _ (spatial r f c),
    Boost.heats_mesh _ (spatial r f c),entropy_integral,mixture_integral]
  refine ⟨he.1,he.2.1,ht,?_⟩
  rw [Rim.mixture_reading _ _ _ hψ hk]
  exact add_neg (ht false) (ht true)

theorem lift_pos {φ : Scalar} (hp : Test φ) (hn : 0 ≤ φ) (hs : tsupport φ ⊆ strip r c v)
    (t z : ℝ) (ha : 0 < φ (cross r c v t z)) : 0 < liftWork c v φ := by
  let ψ := φ ∘ Boost.pull (-v)
  have hk : tsupport ψ ⊆ Rim.domain r c := by
    rw [strip] at hs
    have he := preimage_mono (f := Boost.pull (-v)) hs
    rw [Boost.preimage_cancel] at he
    rwa [show ψ = _ by rfl,Boost.probe_tsupport]
  have hψ : Test ψ := Boost.probe_test _ hp
  have hm : 0 ≤ ψ := fun x => hn (Boost.pull (-v) x)
  have ht : face (Rim.graph c) ![t,r.D*t,z] = Rim.crossing r c t z := by
    funext k
    fin_cases k <;> rfl
  have he := Rim.normal_pos r c ![t,r.D*t,z] hψ hm ((subset_tsupport ψ).trans hk)
    (by rw [ht]; exact ha)
  rw [liftWork,moving,← Boost.probe_cancel v φ,advect_momentum_work _ _ _ _ hψ]
  exact he

def bulkRead (φ : Scalar) (u : Flow.Qty) :=
  ∫ x, Wedge.work φ (readout (flight r f c v) (Flow.summed u)) x

structure Detection (T z : ℝ) (φ : Scalar) : Prop where
  test : Test φ
  positive : 0 ≤ φ
  inside : tsupport φ ⊆ chamber r c v T
  arc : 1 ≤ φ (cross r c v (T/2) z)
  slip : 1 ≤ φ (seam r v (T/2) 0)
  force : 0 < liftWork c v φ
  power : 0 < powerDensity c v z * capillaryWork c v φ
  momentum : bulkRead r f c v φ (.impulse 1) = -2 * liftWork c v φ
  energy : bulkRead r f c v φ .energy = -2 * capillaryWork c v φ
  exchange : powerDensity c v z * bulkRead r f c v φ .energy < 0
  balance : Flow.observed (flight r f c v) φ - Flow.work (flight r f c v) (traction r f c v) φ =
    ∑ l, Flow.heats (flight r f c v) (traction r f c v) φ l
  heats : ∀ l, 0 < Flow.heats (flight r f c v) (traction r f c v) φ l
  entropy : ∀ k, (∫ x, Wedge.work φ (entropyFlux r f c v k) x) < 0
  mixture : (∫ x, Wedge.work φ (mixtureFlux r f c v) x) < 0

theorem detect_at {T z : ℝ} (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k)
    (hc : Rail.criticalSlip r ≤ r.d.V) (hz : |z| < c.R/2) (ha : powerDensity c v z ≠ 0) :
    ∃ φ, Detection r f c v T z φ := by
  obtain ⟨φ,hφ,hn,hs,hx,hj,_,hp⟩ := target_test r c v hT hz ha
  have hk := hs.trans (chamber_inside r c v hT ht)
  have hf := lift_pos r c v hφ hn hk _ _ (lt_of_lt_of_le one_pos hx)
  obtain ⟨he,hh,h₁,h₂⟩ := lab_reading r f c v hφ hn hk hc _ _ (lt_of_lt_of_le one_pos hj)
  obtain ⟨_,hm,hu⟩ := flight_sum r f c v hφ hk
  have hmu : bulkRead r f c v φ (.impulse 1) + 2 * liftWork c v φ = 0 := hm 1
  have hen : bulkRead r f c v φ .energy + 2 * capillaryWork c v φ = 0 := hu
  have hut : bulkRead r f c v φ .energy = -2 * capillaryWork c v φ := by
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left hen
  refine ⟨φ,hφ,hn,hs,hx,hj,hf,hp,?_,hut,?_,he,hh,h₁,h₂⟩
  · rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left hmu
  rw [hut,mul_left_comm]
  exact mul_neg_of_neg_of_pos (by norm_num) hp

theorem detection_iff {T : ℝ} (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k)
    (hc : Rail.criticalSlip r ≤ r.d.V) :
    (∃ z φ, |z| < c.R/2 ∧ Detection r f c v T z φ) ↔ active v := by
  rw [active_iff c]
  constructor
  · rintro ⟨z,φ,hz,h⟩
    exact ⟨z,hz,left_ne_zero_of_mul h.power.ne'⟩
  rintro ⟨z,hz,ha⟩
  obtain ⟨φ,h⟩ := detect_at r f c v hT ht hc hz ha
  exact ⟨z,φ,hz,h⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.chamber_inside
#print axioms Kasumi.Impact.Atlas.Cylinder.lab_reading
#print axioms Kasumi.Impact.Atlas.Cylinder.lift_pos
#print axioms Kasumi.Impact.Atlas.Cylinder.detect_at
#print axioms Kasumi.Impact.Atlas.Cylinder.detection_iff
