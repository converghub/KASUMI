import InteractionClipping

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

variable (a : Range) (N : ℕ) (s : Instant a)
def lowPair := homogeneous a N s a.lo
def highPair := homogeneous a N s a.hi

theorem pair_interval : lowPair a N s ≤ highPair a N s := by
  have he := pair_order (BuriedFV.lower_admits a) (BuriedFV.upper_admits a) a.valid
  have hl : 0 ≤ 4*lag a s := mul_nonneg (by norm_num) (Buried.lag_pos a s.property.1).le
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.1 (Nat.cast_nonneg N)) hl,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.2 (Nat.cast_nonneg N)) hl⟩

theorem pair_width :
    (together (highPair a N s)-together (lowPair a N s))/2 = priorRange a N s := by
  rw [←gap_order (pair_interval a N s),lowPair,highPair,
    pair_gap _ (BuriedFV.lower_admits a) (BuriedFV.upper_admits a) a.valid s.property.1,priorRange]
  ring

variable {a N}
theorem contains_train (T : Buried.Train a) (hn : T.points.length=N) :
    expected T s ∈ Icc (lowPair a N s) (highPair a N s) := by
  subst N
  have h₁ := aggregate_box T (f:=rate) (fun _ _ h k e => (pair_order h k e).1)
  have h₂ := aggregate_box T (f:=partner) (fun _ _ h k e => (pair_order h k e).2)
  have hl : 0 ≤ 4*lag a s := mul_nonneg (by norm_num) (Buried.lag_pos a s.property.1).le
  exact ⟨⟨mul_le_mul_of_nonneg_left h₁.1 hl,mul_le_mul_of_nonneg_left h₂.1 hl⟩,
    ⟨mul_le_mul_of_nonneg_left h₁.2 hl,mul_le_mul_of_nonneg_left h₂.2 hl⟩⟩

theorem train_sum (T : Buried.Train a) (hn : T.points.length=N) :
    together (expected T s) = 4*lag a s*(Buried.powers T.points 1-N) := by
  rw [together,split_moment,hn]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.pair_interval
#print axioms Kasumi.Interaction.pair_width
#print axioms Kasumi.Interaction.contains_train
#print axioms Kasumi.Interaction.train_sum
