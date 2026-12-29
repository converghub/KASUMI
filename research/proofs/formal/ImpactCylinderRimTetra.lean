import ImpactCylinderRimRows

/-! An energy-only test in five inertial frames recovers all mechanical defects. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

abbrev Samples := Fin 5 → ℝ

def tetra (a : ℝ) : Fin 5 → Vec :=
  ![0,![a,a,a],![a,-a,-a],![-a,a,-a],![-a,-a,a]]

def decode (a : ℝ) (s : Samples) : Rows :=
  (s 0, ![(s 1+s 2-s 3-s 4)/(4*a), (s 1-s 2+s 3-s 4)/(4*a),
    (s 1-s 2-s 3+s 4)/(4*a)], (s 1+s 2+s 3+s 4-4*s 0)/(6*a^2))

theorem decode_exact {a : ℝ} (ha : a ≠ 0) (x : Rows) :
    decode a (measurements (tetra a) x) = x := by
  refine Prod.ext (evaluated_origin x) (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> simp [decode,measurements,tetra,evaluate,dot,Fin.sum_univ_three] <;>
      field_simp <;> ring
  simp [decode,measurements,tetra,evaluate,dot,Fin.sum_univ_three]
  field_simp
  ring

theorem tetra_radius (a : ℝ) :
    tetra a 0 = 0 ∧ ∀ i, dot (tetra a i) (tetra a i) ≤ 3*a^2 := by
  refine ⟨rfl,fun i => ?_⟩
  fin_cases i <;> simp [tetra,dot,Fin.sum_univ_three] <;> nlinarith [sq_nonneg a]

variable {I β : Type} [Fintype I] [Fintype β] {p : Flow.Mesh I}
  {W : β → Surface.Layer (Flow.State I)} {φ : Scalar} {A : Set X}

theorem mechanical_decode {a : ℝ} (ha : a ≠ 0) (hp : Boost.Spatial p)
    (hc : Flow.SmoothFlux p) (hφ : Test φ) :
    decode a (energyOnly p W φ ∘ tetra a) = testRows p W φ := by
  rw [show energyOnly p W φ = evaluate (testRows p W φ) from
    funext (frame_quadratic hp hc hφ)]
  exact decode_exact ha _

theorem five_frames_iff {a : ℝ} (ha : a ≠ 0) (hp : Boost.Spatial p)
    (hc : Flow.SmoothFlux p) :
    Conserves p W A ↔ ∀ ψ, Test ψ → tsupport ψ ⊆ A →
      ∀ j, energyOnly p W ψ (tetra a j) = 0 := by
  rw [zero_tests_iff]
  refine forall_congr' fun ψ => forall_congr' fun h => forall_congr' fun _ => ?_
  constructor
  · intro H j
    rw [frame_quadratic hp hc h,H,evaluated_zero]
  intro H
  rw [← mechanical_decode ha hp hc h,show energyOnly p W ψ ∘ tetra a = 0 from funext H]
  simpa using decode_exact ha 0

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.decode_exact
#print axioms Kasumi.Impact.Atlas.Cylinder.tetra_radius
#print axioms Kasumi.Impact.Atlas.Cylinder.mechanical_decode
#print axioms Kasumi.Impact.Atlas.Cylinder.five_frames_iff
