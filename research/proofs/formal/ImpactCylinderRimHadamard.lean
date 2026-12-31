import ImpactCylinderRimCenter

/-! Four sign patterns on the free frames and the resulting trace identity
for any bounded inverse. The four frames may have different speeds. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

abbrev Four := Fin 4
abbrev Quad := Four → Vec

def centered (U : Quad) : Fin 5 → Vec := Fin.cons 0 U

def hadamard : Four → Four → ℝ :=
  ![![1,1,1,1], ![1,1,-1,-1], ![1,-1,1,-1], ![1,-1,-1,1]]

def signs (j : Four) : Samples := Fin.cons 0 (hadamard j)
def centerOnly : Samples := Fin.cons 1 0
def transform (U : Quad) (j : Four) : Vec := ∑ i, hadamard j i • U i

def Recovers (U : Quad) (D : Four → Rows) := ∀ j, measurements (centered U) (D j) = signs j

variable {U : Quad} {D : Four → Rows} {E P M : ℝ}

theorem orthogonal_column (U : Quad) (k : Axis) (i : Four) :
    ∑ j, transform U j k * hadamard j i = 4 * U i k := by
  fin_cases i <;> simp [transform,hadamard,Fin.sum_univ_four] <;> ring

theorem transform_norm (U : Quad) :
    ∑ j, sqv (transform U j) = 4 * ∑ j, sqv (U j) := by
  unfold sqv dot
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i k => U i k * U i k),Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [transform,hadamard,Fin.sum_univ_four]
  ring

theorem reconstruct_axis (h : Width (centered U) E P M) (hd : Recovers U D)
    (k : Axis) : (∑ j, transform U j k • D j) = (0,Pi.single k 4,0) := by
  apply measured_injective h
  rw [map_sum]
  unfold Recovers at hd
  simp_rw [map_smul,hd]
  funext i
  refine Fin.cases ?_ (fun t => ?_) i
  · simp [signs,measurements,evaluate,centered,dot]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,signs,Fin.cons_succ,orthogonal_column]
  simp [measurements,evaluate,centered,dot,Pi.single_apply,mul_ite,mul_comm]

theorem trace_pairing (h : Width (centered U) E P M) (hd : Recovers U D) :
    ∑ j, dot (transform U j) (D j).2.1 = 12 := by
  unfold dot
  rw [Finset.sum_comm]
  have he (k : Axis) : ∑ j, transform U j k * (D j).2.1 k = 4 := by
    have ht := congrArg (fun x : Rows => x.2.1 k) (reconstruct_axis h hd k)
    simpa [Fin.sum_univ_four] using ht
  norm_num [he,Fin.sum_univ_three]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.orthogonal_column
#print axioms Kasumi.Impact.Atlas.Cylinder.transform_norm
#print axioms Kasumi.Impact.Atlas.Cylinder.reconstruct_axis
#print axioms Kasumi.Impact.Atlas.Cylinder.trace_pairing
