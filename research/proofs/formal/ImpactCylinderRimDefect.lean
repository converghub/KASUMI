import ImpactCylinderRimCovariance

/-! A change-of-frame formula without imposing any balance, tag or contact law.
The three physical kinds of row include every surface current. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {I β : Type} (v : Vec) {p : Flow.Mesh I} {J : Flow.Loads I} {A : Set X}
  {W : β → Surface.Layer (Flow.State I)} {e : Flow.Face I}

open Flow (Qty)

def sheetWork (B : Surface.Layer (Flow.State I)) (φ : Scalar) (q : Qty) :=
  match q with
  | .impulse i => pairing B.sheet (momentumFlow B.energy i) φ
  | .energy => pairing B.sheet (energyFlow B.energy) φ
  | _ => 0

theorem sheet_mix (B : Surface.Layer (Flow.State I)) {φ : Scalar} (ht : Test φ) (q : Qty) :
    sheetWork (transportLayer v B) (φ ∘ Boost.pull v) q = Boost.mix v q (sheetWork B φ) := by
  cases q <;> simp [Boost.mix,sheetWork,transportLayer,transported_momentum_work v _ _ ht,
    transported_energy_work v _ ht,dot,mul_comm (v _)]

variable [Fintype I] [Fintype β]

theorem sum_tests (h : Flow.SmoothFlux p) {φ : Scalar} (ht : Test φ) (q : Qty) :
    (∫ x, Wedge.work φ (readout p (Flow.summed q)) x) =
      ∑ i, ∫ x, Wedge.work φ (readout p (Flow.flux i q)) x := by
  rw [← integral_finset_sum _ (fun i _ => work_integrable (global_weak (h i q)).coeff ht)]
  simp only [Wedge.work,readout,Flow.summed,Finset.sum_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => Finset.sum_comm)

def totalDefect (p : Flow.Mesh I) (W : β → Surface.Layer (Flow.State I))
    (φ : Scalar) (q : Qty) :=
  (∫ x, Wedge.work φ (readout p (Flow.summed q)) x) + ∑ b, sheetWork (W b) φ q

theorem total_defect_mix (W : β → Surface.Layer (Flow.State I))
    (hp : Boost.Spatial p) (hc : Flow.SmoothFlux p) {φ : Scalar} (ht : Test φ) (q : Qty) :
    totalDefect (Boost.mesh v p) (transportLayer v ∘ W) (φ ∘ Boost.pull v) q =
      Boost.mix v q (totalDefect p W φ) := by
  unfold totalDefect
  simp only [sum_tests (Boost.smooth_mesh v hc) (Boost.probe_test v ht),
    sum_tests hc ht,Boost.integral_readout v hp hc _ _ ht,Function.comp_apply,sheet_mix v _ ht,
    Boost.mix_add,Boost.mix_sum]

theorem vanishing : Conserves p W A ↔
    ∀ φ, Test φ → tsupport φ ⊆ A →
    totalDefect p W φ .mass = 0 ∧ (∀ i, totalDefect p W φ (.impulse i) = 0) ∧
    totalDefect p W φ .energy = 0 := by
  simp only [Conserves,totalDefect,sheetWork,Finset.sum_const_zero,add_zero]

theorem defect_zero_mix (u : Qty → ℝ) :
    (Boost.mix v .mass u = 0 ∧ (∀ i, Boost.mix v (.impulse i) u = 0) ∧
      Boost.mix v .energy u = 0) ↔
      (u .mass = 0 ∧ (∀ i, u (.impulse i) = 0) ∧ u .energy = 0) := by
  simp only [Boost.mix]
  refine and_congr_right fun h => ?_
  simp only [h,mul_zero,add_zero]
  refine and_congr_right fun hh => ?_
  simp only [hh,mul_zero,Finset.sum_const_zero,add_zero]

theorem conserves_frame_iff (hp : Boost.Spatial p) (hc : Flow.SmoothFlux p) :
    Conserves (Boost.mesh v p) (transportLayer v ∘ W) (Boost.pull v ⁻¹' A) ↔
      Conserves p W A := by
  rw [vanishing,vanishing]
  constructor
  · intro h φ ht hs
    have he := h (φ ∘ Boost.pull v) (Boost.probe_test v ht)
      (by rw [Boost.probe_tsupport]; exact preimage_mono hs)
    simpa only [total_defect_mix v W hp hc ht, defect_zero_mix] using he
  intro h ψ ht hs
  let φ := ψ ∘ Boost.pull (-v)
  have he : tsupport φ ⊆ A := by
    have ha := preimage_mono (f := Boost.pull (-v)) hs
    rw [Boost.preimage_cancel] at ha
    rwa [show φ = _ by rfl,Boost.probe_tsupport]
  have ht' : Test φ := Boost.probe_test (-v) ht
  have hh := h φ ht' he
  have hh' : φ ∘ Boost.pull v = ψ := Boost.probe_cancel v ψ
  rw [← hh']
  simp only [total_defect_mix v W hp hc ht', defect_zero_mix]
  exact hh

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.sheet_mix
#print axioms Kasumi.Impact.Atlas.Cylinder.sum_tests
#print axioms Kasumi.Impact.Atlas.Cylinder.total_defect_mix
#print axioms Kasumi.Impact.Atlas.Cylinder.vanishing
#print axioms Kasumi.Impact.Atlas.Cylinder.defect_zero_mix
#print axioms Kasumi.Impact.Atlas.Cylinder.conserves_frame_iff
