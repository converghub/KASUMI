import InteractionConcentration
import InteractionTangent
import InteractionRectangle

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

open BuriedFV (lower_admits upper_admits copies copied_sum)
variable {l h q r : ℝ} {k m N : ℕ}
variable (s : Instant a) {v : Channels} {d : ℝ}

def fixedExcess (a : Range) (k m : ℕ) := k*(a.hi-1)+m*(a.lo-1)
def remainderP (a : Range) (k m : ℕ) (d : ℝ) := 1+d-fixedExcess a k m
def admissibleRow (a : Range) (N k m : ℕ) (d : ℝ) :=
  N=k+m+1 ∧ Admits a (remainderP a k m d)

def packed (k m : ℕ) (hr : Admits a r) : Buried.Train a :=
  ⟨List.replicate k a.hi ++ List.replicate m a.lo ++ [r],by
    intro x hx
    simp only [List.mem_append,List.mem_replicate,List.mem_singleton] at hx
    rcases hx with (⟨_,rfl⟩|⟨_,rfl⟩)|rfl
    · exact upper_admits a
    · exact lower_admits a
    exact hr⟩

theorem packed_count (k m : ℕ) (hr : Admits a r) :
    (packed k m hr).points.length = k+m+1 := by simp [packed,add_assoc]

theorem packed_sum (k m : ℕ) (hr : Admits a r) (f : ℝ → ℝ) :
    Buried.testSum (packed k m hr).points f = reducedTotal a k m r f := by
  simp [packed,Buried.testSum,reducedTotal,List.sum_replicate,add_assoc]

def spreadScale := 4*lag a s
def excessOf (v : Channels) := together v / spreadScale s
def lowShare (N : ℕ) (d : ℝ) := spreadScale s*(N*rate (1+d/N))
def highShare (k m : ℕ) (d : ℝ) :=
  spreadScale s*reducedTotal a k m (remainderP a k m d) rate

theorem scale_positive : 0 < spreadScale s :=
  mul_pos (by norm_num) (Buried.lag_pos a s.property.1)

theorem recover_together (v : Channels) : spreadScale s * excessOf s v = together v :=
  mul_div_cancel₀ _ (scale_positive s).ne'

theorem packed_pressure (h : admissibleRow a N k m d) :
    Buried.powers (packed k m h.2).points 1 = N+d := by
  rw [Buried.powers,show (fun x : ℝ => x^1)=id by ext;simp,packed_sum,h.1]
  simp only [reducedTotal,id_eq,remainderP,fixedExcess,Nat.cast_add,Nat.cast_one]
  ring

theorem mean_pressure (T : Buried.Train a) (hn : T.points.length=N) (hp : 0 < N)
    (he : Buried.powers T.points 1 = N+d) : Fan.average T = 1+d/N := by
  rw [Fan.average,hn,he,add_div,div_self (by positivity : (N:ℝ)≠0)]

theorem mean_row (h : admissibleRow a N k m d) : Admits a (1+d/N) := by
  let U := packed k m h.2
  have hn : U.points.length=N := (packed_count _ _ _).trans h.1.symm
  have hp : 0 < N := by rw [h.1];omega
  rw [←mean_pressure U hn hp (packed_pressure h)]
  exact admissible_mean U (hn.symm ▸ hp)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.packed_count
#print axioms Kasumi.Interaction.packed_sum
#print axioms Kasumi.Interaction.scale_positive
#print axioms Kasumi.Interaction.recover_together
#print axioms Kasumi.Interaction.packed_pressure
#print axioms Kasumi.Interaction.mean_pressure
#print axioms Kasumi.Interaction.mean_row
