import RawRankWitness

/-! Two rank inequalities are uniformly sufficient, and one can fail even if the cutoff is designed after seeing all pressures. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

theorem two_required (rs : List Cut) (hs : rs.length≤1) :
    ¬ ∀ A : Train pairRange, compatiblePair A ↔
        Watch 0 (fun _ => 0) 0 0 (plain pairData) rs A := by
  intro h
  have h₁ : (0:ℝ)∈Set.Icc 0 3 := by norm_num
  have h₂ : (1:ℝ)∈Set.Icc 0 3 := by norm_num
  have h₃ : (3:ℝ)∈Set.Icc 0 3 := by norm_num
  have he := (h _).mp ((sample_range h₂).mpr (by norm_num))
  have hx := (sample_range h₁).not.mpr (by norm_num)
  have hz := (sample_range h₃).not.mpr (by norm_num)
  rcases rs with _|⟨r,_|⟨s,ss⟩⟩
  · exact hx ((h _).mpr ⟨sample_fit h₁,by simp⟩)
  · rcases single_cut (sample_pin h₃) (sample_pin h₂) (sample_pin h₁)
      (by norm_num) (by norm_num) r (he.2 r (List.mem_singleton_self _)) with ha|ha
    · exact hz ((h _).mpr ⟨sample_fit h₃,List.forall_mem_singleton.mpr ha⟩)
    exact hx ((h _).mpr ⟨sample_fit h₁,List.forall_mem_singleton.mpr ha⟩)
  simp at hs

theorem two_sufficient (o : PressureScan.Data) (h : Basis o a) (hc : Chain B)
    (hn : o.n=B.length) :
    (retained o B).length≤2 ∧ retained o B⊆cuts B ∧
      ∀ A : Train a, FromRaw D g y₀ α o B A ↔ Watch D g y₀ α (plain o) (retained o B) A :=
  ⟨(kept ..).1,(kept ..).2,by rw [recovery_record D g y₀ α h hc hn];intro; rfl⟩

end Kasumi.RawRank
#print axioms Kasumi.RawRank.two_required
#print axioms Kasumi.RawRank.two_sufficient
