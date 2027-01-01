import medium_duo_inverse
import medium_duo_work
import medium_reduction

/-! A translation and a shear share one compression port. The four
dissipative readings sample the center, edge, inclusion center and
edge minus center. Each reading supplies its own conjugate load. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def probe (w : Duo) : Port Duo where
  μ := Measure.dirac 0
  finite := inferInstance
  K := {0}
  compact := isCompact_singleton
  inside := by simp
  probe := fun _ => w
  smooth := contDiff_const
  wind := fun _ => 0
  regular := contDiff_const

def channel : Fin 4 → Duo := ![vec2 1 1, vec2 1 2, vec2 1 (5/4), vec2 0 1]

def twin (I : Inertia duoKernel lake) : System Duo :=
  ⟨duoKernel,lake,probe (vec2 1 2),fun i => probe (channel i),1,by norm_num,I⟩

def readout (w v : Duo) : ℝ := w 0 * v 0 + w 1 * v 1

theorem readout_eq (w v : Duo) : ⟪w,v⟫ = readout w v := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [readout,mul_comm]

def forcing (y : State Duo) (j : Fin 2) : ℝ :=
  let v := y.2.1
  let c := 1 + max (heat y.2.2) 0
  Reaction.push (-readout (vec2 1 2) v) * vec2 1 2 j -
    c * ∑ i, channel i j * readout (channel i) v

def twinField (α : ℝ) (y : State Duo) : State Duo :=
  let b := y.1 1
  let v := y.2.1
  let u := readout (vec2 1 2) v
  let c := 1 + max (heat y.2.2) 0
  let g := forcing y 1 - (momentA lake * b + momentB lake * b^3)
  (v, invert2 lake α (forcing y 0) g, fun i => c * (readout (channel i) v)^2,
    Reaction.heat (-u), Sweep.reversible (-u), Sweep.supply 0 u)

variable (I : Inertia duoKernel lake)

theorem twin_applied (y : State Duo) (j : Fin 2) :
    applied (twin I) y.2.1 y.2.2 j = forcing y j := by
  have hs (f : Fin 4 → Duo) : (∑ i, f i) j = ∑ i, f i j :=
    map_sum (EuclideanSpace.proj (𝕜:=ℝ) j) f Finset.univ
  simp only [applied,twin,Port.load,Port.drag,probe,factor,forcing,hs,readout_eq,integral_dirac]
  simp [mul_comm, hs]

theorem twin_stress (q : Duo) :
    stress duoKernel lake q = vec2 0 (momentA lake * q 1 + momentB lake * (q 1)^3) := by
  apply ext_inner_right ℝ
  intro w
  rw [stress_work _ _ (shear_valid _ (duo_simple q) _), duo_work, vec2_work, zero_mul, zero_add]

theorem twin_field (y : State Duo) :
    field (twin I) y = twinField I.weight y := by
  have he : applied (twin I) y.2.1 y.2.2 - stress duoKernel lake y.1 =
      vec2 (forcing y 0) (forcing y 1 - (momentA lake * y.1 1 + momentB lake * (y.1 1)^3)) := by
    ext i
    fin_cases i <;> simp [twin_stress,twin_applied,vec2_zero,vec2_one]
  have ha : acceleration (twin I) y =
      invert2 lake I.weight (forcing y 0)
        (forcing y 1 - (momentA lake * y.1 1 + momentB lake * (y.1 1)^3)) := by
    change solveMass I (applied (twin I) y.2.1 y.2.2 - stress duoKernel lake y.1) = _
    rw [he, invert2_eq]
  rw [field,ha]
  simp only [twinField,changes,twin,factor,Port.loss,Port.shock,Port.rev,Port.input,probe,readout_eq,integral_dirac]
  simp

theorem twin_start : acceleration (twin I) (start (vec2 0 1) 0) =
    invert2 lake I.weight 0 (-(momentA lake + momentB lake)) := by
  change solveMass I (applied (twin I) 0 0 - stress duoKernel lake (vec2 0 1)) = _
  rw [quiet_force _ (fun _ => rfl),twin_stress,← invert2_eq lake I]
  congr 1
  ext i
  fin_cases i <;> simp [vec2_zero,vec2_one]

theorem twin_energy (q v : Duo) (z : Book) :
    energy (twin I) (q,v,z) =
      ((mass0 lake + I.weight) * (v 0)^2 + 2 * mass1 lake * v 0 * v 1 +
        (mass2 lake + I.weight) * (v 1)^2) / 2 + stored duoKernel lake 0 +
      momentA lake * (q 1)^2 / 2 + momentB lake * (q 1)^4 / 4 := by
  have hs (p : Duo) :
      stored duoKernel lake p =
        stored (shearKernel profile profile_smooth) lake (p 1) := by
    simp only [stored,density,vol,matrix,duo_grad]
  have hr := reduced_energy lake 0 (q 1) 0 0
  simp only [energy,lakeSystem,driven,baseline_form,← massOp_apply,map_zero,
    ContinuousLinearMap.zero_apply,zero_pow (by decide : 2 ≠ 0),mul_zero] at hr
  change bilinear I v v / 2 + stored duoKernel lake q = _
  rw [duo_mass,hs q,hs 0,PiLp.zero_apply]
  linarith only [hr]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.readout_eq
#print axioms Kasumi.FreeBoundary.Medium.twin_applied
#print axioms Kasumi.FreeBoundary.Medium.twin_stress
#print axioms Kasumi.FreeBoundary.Medium.twin_field
#print axioms Kasumi.FreeBoundary.Medium.twin_start
#print axioms Kasumi.FreeBoundary.Medium.twin_energy
