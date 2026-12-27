import RawRankLimit
import ConditionPair

/-! A two-pressure family with an interior feasible segment and exact history. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

def sample : List Span := [(2,4),(5,7)]
def witness (d : ℝ) (hd : d∈Set.Icc (0:ℝ) 3) : Train pairRange :=
  ⟨[5-d,5+d],pair_valid ⟨by linarith only [hd.1],hd.2⟩⟩

def compatiblePair := FromRaw (a:=pairRange) 0 (fun _ => 0) 0 0 pairData sample

theorem sample_order : Chain sample := by
  rw [←band_order]
  decide

theorem sample_fit {d : ℝ} (hd : d∈Set.Icc (0:ℝ) 3) :
    FitsScan 0 (fun _ => 0) 0 0 (witness d hd) (plain pairData).n (plain pairData).s
      (plain pairData).ε (realRow (plain pairData).raw) := by
  refine wide_measure _ _ _ _ pair_basis rfl ((pair_agrees _ rfl).mpr ?_)
  norm_num [witness,powers,testSum]

theorem sample_pin {d : ℝ} (hd : d∈Set.Icc (0:ℝ) 3) :
    Pinned (plain pairData) (witness d hd) (64-d^2) := by
  have hh := pinned_of_fits _ _ _ _ (plain_basis pair_basis) (sample_fit hd)
  rwa [pair_product (witness d hd) (d:=d) rfl] at hh

theorem sample_range {d : ℝ} (hd : d∈Set.Icc (0:ℝ) 3) :
    compatiblePair (witness d hd) ↔ d∈Set.Icc (1:ℝ) 2 := by
  have ho : (witness d hd).points.Pairwise (·≤·) := by
    simp [witness];linarith only [hd.1]
  have hh := (positions (B:=sample) ho rfl).symm.trans (matching sample_order rfl)
  have hp := sample_fit hd
  have h₁ : (witness d hd).points.length=pairData.n := hp.1
  have h₂ : Agrees 0 (fun _ => 0) 0 0 (witness d hd) pairData.s pairData.n (realRow pairData.raw) := hp.2.1
  rw [compatiblePair,FromRaw,and_iff_right h₁,and_iff_right h₂,←hh]
  simp only [Places,witness,sample,List.forall₂_cons,Inside,Fiber.interval,Set.mem_Icc]
  norm_num
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith [hd.1,hd.2]

end Kasumi.RawRank
#print axioms Kasumi.RawRank.sample_order
#print axioms Kasumi.RawRank.sample_fit
#print axioms Kasumi.RawRank.sample_pin
#print axioms Kasumi.RawRank.sample_range
