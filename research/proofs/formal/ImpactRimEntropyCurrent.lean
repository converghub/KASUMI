import ImpactRimEntropyState

/-! The current used in the inequality contains the physical heat flux
and temperature. A continuation of the transported label is used only
for the global smoothness hypothesis in the atlas integration theorem. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

open scoped Topology
variable (r : Rig) (f : Profile) (c : Arc) (b i j : Bool) (m : Flow.State Bool) (x : X)

def entropyCurrent : Current := fun k z =>
  let B := m.phase i
  mass B k z * specificEntropy r c i m z + Fin.cases 0 (B.q z) k / B.θ z

def guardFactor := Rail.factor i x + Real.smoothTransition (x 2 - 2) * (x 2 - 2)

theorem guard_eq (hy : x 2 ≤ 2) : guardFactor i x = Rail.factor i x := by
  rw [guardFactor,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy),zero_mul,add_zero]

theorem guard_positive : 0 < guardFactor i x := by
  rcases lt_or_ge (x 2) 2 with h|h
  · rw [guard_eq i x h.le]
    exact Rail.factor_pos i x h
  rcases lt_or_ge (x 2) 3 with hy|hy
  · refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg (Real.smoothTransition.nonneg _)
      (sub_nonneg.mpr h))
    cases i <;> simp [Rail.factor,Film.sign] <;> linarith
  rw [guardFactor,Real.smoothTransition.one_of_one_le (by linarith only [hy])]
  cases i <;> simp [Rail.factor,Film.sign] <;> linarith

theorem guard_smooth : ContDiff ℝ 1 (guardFactor i) := by
  have h : ContDiff ℝ 1 (fun z : X => z 2 - 2) :=
    (contDiff_apply ℝ ℝ (2 : Slot)).sub contDiff_const
  exact (Rail.factor_smooth i).add ((Real.smoothTransition.contDiff.comp h).mul h)

def guardedLabel := if m.resistance 0 false true = 0 then 1 else guardFactor i x

def referenceTemp :=
  let B := m.phase i
  let g := entropyEOS r c m
  (B.p x + g.pInf) / ((g.γ - 1) * B.ρ x) / g.cv

def continuedCurrent : Current := fun k z =>
  let B := m.phase i
  let H := guardedLabel i m z
  mass B k z * (specific (entropyEOS r c m) B z / H) +
    Fin.cases 0 (B.q z) k / (B.θ z + referenceTemp r c i m z * (H - thermalLabel i m z))

theorem continued_eq (hy : x 2 ≤ 2) (k : Slot) :
    continuedCurrent r c i m k x = entropyCurrent r c i m k x := by
  have he : guardedLabel i m x = thermalLabel i m x := by
    rw [guardedLabel,guard_eq i x hy,thermalLabel]
  simp only [continuedCurrent,entropyCurrent,specificEntropy,he,sub_self,mul_zero,add_zero]

theorem continued_density (hy : x 2 < 2) :
    density (continuedCurrent r c i) m x = density (entropyCurrent r c i) m x := by
  unfold density divergence
  apply Finset.sum_congr rfl
  intro k _
  have he : continuedCurrent r c i m k =ᶠ[𝓝 x] entropyCurrent r c i m k := by
    have ht : Continuous (fun z : X => z 2) := continuous_apply _
    filter_upwards [ht.continuousAt.eventually (eventually_lt_nhds hy)] with z hz
    exact continued_eq r c i m z hz.le k
  exact congrArg (fun D : X →L[ℝ] ℝ => D (basis k)) he.fderiv_eq

theorem continued_jump (e : Flow.Face Bool) (hy : point e 2 ≤ 2) :
    jump (continuedCurrent r c i) e = jump (entropyCurrent r c i) e := by
  simp only [jump,normal,Wedge.work,continued_eq r c i _ _ hy]

theorem continued_work {φ : Scalar} (hs : tsupport φ ⊆ domain r c) :
    Wedge.work φ (readout (mesh r f c) (continuedCurrent r c i)) =
      Wedge.work φ (readout (mesh r f c) (entropyCurrent r c i)) := by
  funext z
  by_cases h : z ∈ tsupport φ
  · simp only [Wedge.work,readout,continued_eq r c i _ z (hs h).1.2.2.le]
  simp [Wedge.work,dx,fderiv_of_not_mem_tsupport ℝ h]

theorem continued_data :
    EqualData (density (continuedCurrent r c i)) (density (entropyCurrent r c i))
      (jump (continuedCurrent r c i)) (jump (entropyCurrent r c i)) (mesh r f c) (domain r c) := by
  refine ⟨Eventually.of_forall fun z hz => continued_density r c i _ z hz.1.2.2,?_⟩
  exact edges_local (law r f c).2 Subset.rfl
    (fun e h _ => continued_jump r c i e h.1.2.2.le)

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.guard_eq
#print axioms Kasumi.Impact.Atlas.Rim.guard_positive
#print axioms Kasumi.Impact.Atlas.Rim.guard_smooth
#print axioms Kasumi.Impact.Atlas.Rim.continued_eq
#print axioms Kasumi.Impact.Atlas.Rim.continued_density
#print axioms Kasumi.Impact.Atlas.Rim.continued_jump
#print axioms Kasumi.Impact.Atlas.Rim.continued_work
#print axioms Kasumi.Impact.Atlas.Rim.continued_data
