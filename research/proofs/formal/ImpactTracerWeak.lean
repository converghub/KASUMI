import ImpactTracerTrace

/-! The tests may be independent on all four pairs of strip and
stream. Gas has the prescribed inflow at the left end. Liquid and
plate conserve mass even for tests nonzero at the axial walls. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (ψ : Scalar)

def initialMaterial : Matter → Row
  | .gas => initialGas w
  | .liquid => .cell (still 0) (still S.depth) (wet d S.liquid 0 b i)
  | .solid => sheet d b i (support w)

def finalMaterial : Matter → Row
  | .gas => w.gas
  | .liquid =>
    if S.water.delta S.load < 0 then
      let L := Row.cell (path 0 0 S.water.v) (reverseLine S) (wet d S.water.post S.water.v b i)
      let R := Row.cell (Release.forward S) (aligned S) (wet d (S.water.out S.load) S.speed b i)
      (L.join (Release.cell d S b i) 0 0).join R 0 0
    else sheet d b i (returnFlow S)
  | .solid => sheet d b i (moving w)

def MassTest (m : Matter) :=
  EndPeriodic ψ ∧
    (∀ z : X, z 0 = w.start → ψ z = 0) ∧ (∀ z : X, z 0 = w.finish → ψ z = 0) ∧
    (m = .gas → ∀ z : X, z 1 = w.left → ψ z = 0)

theorem initial_total (t : ℝ) :
    (sheet d b i (waiting w)).sectionAt .density ψ t =
      (initialMaterial d w b i .gas).sectionAt .density ψ t +
      (initialMaterial d w b i .liquid).sectionAt .density ψ t +
      (initialMaterial d w b i .solid).sectionAt .density ψ t := by
  simp only [initialMaterial,waiting,sheet,Row.sectionAt,Row.volume,add_assoc]

theorem final_total (t : ℝ) :
    (lastRow d w b i).sectionAt .density ψ t =
      (finalMaterial d w b i .gas).sectionAt .density ψ t +
      (finalMaterial d w b i .liquid).sectionAt .density ψ t +
      (finalMaterial d w b i .solid).sectionAt .density ψ t := by
  simp only [lastRow,finalMaterial]
  split <;> simp only [Release.after,Release.upstream,Release.downstream,coupled,sheet,
    Row.sectionAt,Row.volume,add_assoc]

variable {ψ}

theorem material_trace (m : Matter) (hp : Continuous ψ) (hz : EndPeriodic ψ) :
    materialTrace d w b i ψ m =
      (finalMaterial d w b i m).sectionAt .density ψ w.finish -
      (initialMaterial d w b i m).sectionAt .density ψ w.start -
      if m = .gas then inflowMass w w.start w.finish ψ else 0 := by
  cases m with
  | gas => exact gas_trace w hp hz
  | solid =>
    rw [if_neg (by decide : Matter.solid ≠ .gas),sub_zero]
    exact solid_trace d w b i hz
  | liquid =>
    rw [materialTrace,stream_trace d w b i hp hz,gas_trace w hp hz,solid_trace d w b i hz,
      if_neg (by decide : Matter.liquid ≠ .gas),final_total,initial_total]
    simp only [finalMaterial,initialMaterial]
    ring

theorem mass_test_outer {φ : Bool → Scalar} (hs : OuterZero w φ) (m : Matter) :
    MassTest w (φ b) m := by
  refine ⟨?_,fun z h => hs b z (.inl h),fun z h => hs b z (.inr (.inl h)),
    fun _ z h => hs b z (.inr (.inr (.inl h)))⟩
  intro t x y
  exact (hs b _ (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))).trans
    (hs b _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).symm

theorem mass_test_supported (hs : w.Supported ψ) (m : Matter) :
    MassTest w ψ m := by
  refine ⟨?_,fun z h => hs z (fun hz => hz.1.ne h.symm),
    fun z h => hs z (fun hz => hz.2.1.ne h),fun _ z h => hs z (fun hz => hz.2.2.1.ne h.symm)⟩
  intro t x y
  exact (hs _ (fun hz => hz.2.2.2.2.2.2.2.ne rfl)).trans
    (hs _ (fun hz => hz.2.2.2.2.2.2.1.ne rfl)).symm

theorem material_boundary_zero (m : Matter) (hp : Continuous ψ) (hs : MassTest w ψ m) :
    materialTrace d w b i ψ m = 0 := by
  obtain ⟨hz,ha,he,hl⟩ := hs
  rw [material_trace d w b i m hp hz,Row.end_zero _ _ he,Row.end_zero _ _ ha,sub_zero]
  split
  · rename_i hm
    have hx (y : Vec) : ψ (location (still w.left) y) = 0 := hl hm _ (still_pos _ _)
    simp only [inflowMass,span,hx,integral_zero,zero_mul,sub_zero]
  exact sub_zero _

variable (h : S.Oriented) (hp : ContDiff ℝ 1 ψ)
include h hp

theorem material_balance (m : Matter) (hz : EndPeriodic ψ) :
    IntegrableOn (Wedge.work ψ (materialMass d w b i m)) w.box volume ∧
      (∫ z in w.box, ∑ k, materialMass d w b i m k z * dx k ψ z) =
        (finalMaterial d w b i m).sectionAt .density ψ w.finish -
        (initialMaterial d w b i m).sectionAt .density ψ w.start -
        if m = .gas then inflowMass w w.start w.finish ψ else 0 := by
  rw [←material_trace d w b i m hp.continuous hz]
  exact material_integral d w b i h hp m

theorem material_weak (m : Matter) (hs : MassTest w ψ m) :
    IntegrableOn (Wedge.work ψ (materialMass d w b i m)) w.box volume ∧
      (∫ z in w.box, ∑ k, materialMass d w b i m k z * dx k ψ z) = 0 := by
  obtain ⟨hi,he⟩ := material_integral d w b i h hp m
  exact ⟨hi,he.trans (material_boundary_zero d w b i m hp.continuous hs)⟩

theorem material_mass (hs : w.Supported ψ) (m : Matter) :
    IntegrableOn (Wedge.work ψ (materialMass d w b i m)) w.box volume ∧
      (∫ z in w.box, ∑ k, materialMass d w b i m k z * dx k ψ z) = 0 :=
  material_weak d w b i h hp m (mass_test_supported w hs m)

omit hp in
theorem material_outer {φ : Bool → Scalar} (hφ : ContDiff ℝ 1 (φ b))
    (hs : OuterZero w φ) (m : Matter) :
    IntegrableOn (Wedge.work (φ b) (materialMass d w b i m)) w.box volume ∧
      (∫ z in w.box, ∑ k, materialMass d w b i m k z * dx k (φ b) z) = 0 :=
  material_weak d w b i h hφ m (mass_test_outer w b hs m)

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.initial_total
#print axioms Kasumi.Impact.Solution.final_total
#print axioms Kasumi.Impact.Solution.material_trace
#print axioms Kasumi.Impact.Solution.mass_test_outer
#print axioms Kasumi.Impact.Solution.mass_test_supported
#print axioms Kasumi.Impact.Solution.material_boundary_zero
#print axioms Kasumi.Impact.Solution.material_balance
#print axioms Kasumi.Impact.Solution.material_weak
#print axioms Kasumi.Impact.Solution.material_mass
#print axioms Kasumi.Impact.Solution.material_outer
