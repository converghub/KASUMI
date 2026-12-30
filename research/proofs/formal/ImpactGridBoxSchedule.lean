import ImpactGridBoxErrorAll

/-!
For each positive rational tolerance the required number of bits grows at most
logarithmically in the panel and sweep counts, inverse time, kinetic amplitude and
inverse tolerance.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def requiredBits (ε T U : ℚ) (d : Grid) : ℕ :=
  bitsFor ε (max 1 |U| * gridScale T d)

theorem schedule_formula (ε T U : ℚ) (d : Grid) :
    requiredBits ε T U d =
      16 * max 2 (Nat.clog 16384 ⌈max 1 |U| *
        (((2*d.n:ℚ)^2*(d.j+1)+1)*(1+1/(2*T)) + (1+1/(2*(T/d.n)))) *
        roundoff 0/ε⌉₊) := by
  rw [requiredBits,bitsFor,blockCount_eq]
  rfl

variable {ε U C ν k : ℚ}

theorem schedule_spec (hε : 0 < ε) (ht : 0 < T) (hp : requiredBits ε T U d ≤ p) :
    32 ≤ p ∧ gridScale T d * roundoff p ≤ ε ∧ |U| * (gridScale T d * roundoff p) ≤ ε := by
  have h := mul_nonneg (gridScale_pos ht d).le (roundoff_pos p).le
  have hA := mul_nonneg (le_trans zero_le_one (le_max_left 1 |U|)) (gridScale_pos ht d).le
  have he := bitsFor_spec hε hA hp
  rw [mul_assoc] at he
  exact ⟨(bitsFor_min _ _).trans hp,
    (le_mul_of_one_le_left h (le_max_left _ _)).trans he,
    (mul_le_mul_of_nonneg_right (le_max_right _ _) h).trans he⟩

theorem scheduled (hε : 0 < ε) (ht : 0 < T) (hu : T ≤ 100)
    (hp : requiredBits ε T U d ≤ p) (C ν k : ℚ) :
    (∃ s, factors p T d = some s ∧ Covers T d s ∧ Signed d s ∧ Uniform ε s) ∧
    (∃ y, increment p T U C ν k d = some y ∧
      Holds y (SurveyApp.forwardIncrements T U C ν k d) ∧ width y ≤ ε) := by
  obtain ⟨h₁,h₂,h₃⟩ := schedule_spec hε ht hp
  have hf := factors_some p ht hu d
  have he := increment_some p ht hu U C ν k d
  exact ⟨⟨_,hf,weights_cover p ht hu d,factors_signed ht hu hf,
    uniform_mono (factor_control h₁ ht hu d) h₂⟩,
    ⟨_,he,increment_holds ht hu he,(signal_control h₁ ht hu d U C ν k).trans h₃⟩⟩

theorem scheduled_case {z : Atlas.Rail.AppMaterial.Inputs} (e : Atlas.Rail.AppMaterial.Legal z)
    (hε : 0 < ε) (hu : z.duration ≤ 100)
    (hp : requiredBits ε z.duration (kinetic z) d ≤ p) :
    ∃ s y, factors p z.duration d = some s ∧ output p z d = some y ∧
      Covers z.duration d s ∧ Signed d s ∧ Uniform ε s ∧
      Holds y (SurveyApp.output e d) ∧ width y ≤ ε := by
  obtain ⟨⟨s,hs,hc,ha,hf⟩,⟨y,hy,_,hw⟩⟩ :=
    scheduled hε e.2.2.2.2.2.2.1 hu hp (loading z) z.nu z.stiffness
  exact ⟨s,y,hs,hy,hc,ha,hf,output_holds e hu hy,hw⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.schedule_formula
#print axioms Kasumi.Impact.Port.GridBox.schedule_spec
#print axioms Kasumi.Impact.Port.GridBox.scheduled
#print axioms Kasumi.Impact.Port.GridBox.scheduled_case
