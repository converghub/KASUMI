import ImpactAppMaterialRisk

/-! End-to-end statement for a rational material report. The time flag concerns a sufficient test. Failure of the test does not imply instability or invalidate a heat budget. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.AppMaterial
open Coupled MeasureTheory Set PhaseAffine Control

open Stability

variable {z : Inputs} {p : Output}

def Certification (h : Legal z) (p : Output) : Prop :=
  let r := rig h
  let f := vortex h
  let c := vessel h.2.2.2
  let ws := tracking r c z.length
  let S := Reinforced.material r (coefficient z)
  let C := Reinforced.material r (design z).1
  check z p = true ∧
  (p.within = true ↔ (z.duration:ℝ) ≤ if z.certified then Reinforced.window r else horizon r) ∧
  (z.certified = true → p.within = true ∧ S = C) ∧
  (∀ x : X, x 2 = -1/2 → Observable r f x z.mach z.shockMach z.curl) ∧
  Rim.Sample r c ws 0 z.duration ∧
  (p.exposure.exact:ℝ) = exposure r (Control.unit (slab 0 z.duration ws)) ∧
  (p.exposure.exact:ℝ) = 2*(z.duration:ℝ)*z.radius ∧
  (∀ u q, read h q = Stability.swap (read h u) ((q-u)*(p.exposure.exact:ℝ))) ∧
  JointRisk h ∧
  (∀ x : X, (0 < visc r.d true x ↔ x 0 < (limit z:ℝ)) ∧
    (visc r.d true x = 0 ↔ x 0 = (limit z:ℝ))) ∧
  (∀ J G, S.W (tilt J G) = reinforced r.d.k (tilt J G) ∧
    S.P (tilt J G) = reinforcedPiola r.d.k (tilt J G)) ∧
  (∀ v : Models r,
    Window.report r f c S ws 0 z.duration (Stability.heat v) =
      arcBook r f c ws 0 z.duration (Stability.heat v) ∧
    ∀ j i x (hy : x 2 < 2), Window.rankTest r S v j i x hy
      Reinforced.polarization Reinforced.direction 0 = (transverse z:ℝ)) ∧
  (p.within = true → ∀ v : Models r, ∀ x : X, 0 < x 0 → x 0 < (z.duration:ℝ) →
    1 ≤ x 2 → ∀ (hy : x 2 < 2) j i a b u, (a ≠ 0 ∧ b ≠ 0) ∨ u ≠ 0 →
    0 < Window.rankTest r S v j i x hy a b u) ∧
  Supported r (design z).1 (joint z) ∧
  Supported r p.certifiedWeight.highDecimal p.certifiedMixedMargin.lowDecimal ∧
  Supported r p.certifiedWeight.highBinary p.certifiedMixedMargin.lowBinary ∧
  Window.Unchanged r f c C ws 0 z.duration ∧
    ∃ v : Models r, Stability.heat v = (z.fraction:ℝ) * cap r ∧
      Persistent r f c v ∧ Window.Valid r f c C (design z).1 v

theorem certify (h : Legal z) (hp : check z p = true) : Certification h p := by
  obtain ⟨he,hc⟩ := time_range h hp
  obtain ⟨hs,hd,hb⟩ := rounded h hp
  obtain ⟨hf,hr⟩ := record_exposure h hp
  refine ⟨hp,he,fun hy => ⟨hc hy,?_⟩,fun _ => observation h,moving_sample h,
    hf,hr,read_difference h hp,joint_risk h,endpoint h,
    same _ _,fun v => ⟨allocation _ _ _ _ _ _ _ _,selected h v⟩,accepted h hp,
    hs,hd,hb,sharp_interval h⟩
  simp only [coefficient,hy,if_true]

end Kasumi.Impact.Atlas.Rail.AppMaterial
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.certify
