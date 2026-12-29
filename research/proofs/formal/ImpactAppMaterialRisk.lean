import ImpactAppMaterialPhysics

/-! The same sharp exposure applies to every signed combination of five heats and work. The extension with three errors prices the specified product uncertainty set. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.AppMaterial
open Coupled MeasureTheory Set PhaseAffine Control

open Stability Film

variable {z : Inputs} {p : Output}

def read (h : Legal z) (q : ℝ) :=
  let r := rig h
  let c := vessel h.2.2.2
  Window.report r (vortex h) c (Reinforced.material r (coefficient z))
    (tracking r c z.length) 0 z.duration q

theorem read_difference (h : Legal z) (hp : check z p = true) (u q : ℝ) :
    read h q = Stability.swap (read h u) ((q-u)*(p.exposure.exact:ℝ)) := by
  simp only [read,allocation,(record_exposure h hp).1]
  exact arc_move _ _ (moving_sample h) u q

theorem half_width (h : Legal z) :
    let r := rig h
    let c := vessel h.2.2.2
    let ws := tracking r c z.length
    width r (Control.unit (slab 0 z.duration ws))/2 =
      cap r * (z.duration:ℝ) * z.radius := by
  intro r c ws
  have ht : 0 < (z.duration:ℝ) := by exact_mod_cast h.2.2.2.2.2.2.1
  have hl : 0 < (z.length:ℝ) := by exact_mod_cast h.2.2.2.2.2.1
  dsimp only [ws]
  rw [width,solid_exposure r c ht hl]
  change cap r * (2 * (z.duration:ℝ) * (z.radius:ℝ))/2 = _
  ring

def JointRisk (h : Legal z) :=
  let r := rig h
  ∀ d w D R U α β γ y ε, 0 ≤ R → 0 ≤ U →
    ((∀ v : Models r, ∀ a b c, CoupledErrors D R U a b c →
      |observe d w (read h (Stability.heat v)) + α*a + β*b + γ*c - y| ≤ ε) ↔
      |observe d w (read h (cap r/2)) + α*D - y| +
      (|w 0-d| * (cap r * z.duration * z.radius) + |α-β| * R + |β-γ| * U) ≤ ε)

theorem joint_risk (h : Legal z) : JointRisk h := by
  intro d w D R U α β γ y ε hr hu
  simp only [read,allocation]
  rw [arc_risk (vortex h) _ (moving_sample h) d w D α β γ y ε hr hu,
    Stability.price,Film.margin,half_width h,add_assoc (|w 0-d| * _)]

theorem weighted (h : Legal z) (d : ℝ) (w : Fin 5 → ℝ) (y ε : ℝ) :
    let r := rig h
    (∀ v : Models r, |observe d w (read h (Stability.heat v)) - y| ≤ ε) ↔
      |observe d w (read h (cap r/2)) - y| +
        |w 0-d| * (cap r * z.duration * z.radius) ≤ ε := by
  intro r
  have he := joint_risk h d w 0 0 0 0 0 0 y ε le_rfl le_rfl
  simp only [zero_mul,add_zero,sub_self,abs_zero,mul_zero] at he
  rw [← he]
  exact ⟨fun H v _ _ _ _ => H v,fun H v => H v 0 0 0 (by simp [CoupledErrors])⟩

theorem three_prices (h : Legal z) (y ε : ℝ) :
    let r := rig h
    let a := cap r * (z.duration:ℝ) * z.radius
    let C := read h (cap r/2)
    ((∀ v : Models r, |(read h (Stability.heat v)).front - y| ≤ ε) ↔
      |C.front - y| + a ≤ ε) ∧
    ((∀ v : Models r, |(read h (Stability.heat v)).work - y| ≤ ε) ↔
      |C.work - y| + a ≤ ε) ∧
    ((∀ v : Models r, |observe 0 (fun _ => 1) (read h (Stability.heat v)) - y| ≤ ε) ↔
      |observe 0 (fun _ => 1) C - y| + a ≤ ε) := by
  refine ⟨?_,?_,?_⟩
  · simpa [observe] using weighted h 0 ![1,0,0,0,0] y ε
  · simpa [observe] using weighted h 1 (fun _ => 0) y ε
  · simpa using weighted h 0 (fun _ => 1) y ε

end Kasumi.Impact.Atlas.Rail.AppMaterial
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.read_difference
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.half_width
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.joint_risk
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.weighted
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.three_prices
