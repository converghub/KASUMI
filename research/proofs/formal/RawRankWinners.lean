import RawRankFold

/-! Two rank-labelled input inequalities retain the whole intersection, including an empty one. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

variable {c d : Cut} {cs : List Cut}

def winner (f : Cut → ℚ) (c : Cut) : List Cut → Cut
  | [] => c
  | d::ds => let e := winner f d ds
             if f e≤f c then c else e

theorem win (f : Cut → ℚ) (c : Cut) (cs : List Cut) :
    winner f c cs ∈ c::cs ∧ ∀ d∈c::cs, f d≤f (winner f c cs) := by
  induction cs generalizing c with
  | nil => simp [winner]
  | cons d ds ih =>
    obtain ⟨he,hf⟩ := ih d
    rw [winner]
    split
    · rename_i h
      refine ⟨List.mem_cons_self,fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl|ht
      · exact le_rfl
      exact (hf _ ht).trans h
    rename_i h
    refine ⟨List.mem_cons_of_mem _ he,fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl|ht
    · exact (not_le.mp h).le
    exact hf t ht

def leftCut (P : List ℚ) (I : Span) (c : Cut) := (slab P I c).1
def rightCut (P : List ℚ) (I : Span) (c : Cut) := -(slab P I c).2

def winners (P : List ℚ) (I : Span) : List Cut → List Cut
  | [] => []
  | c::cs => [winner (leftCut P I) c cs,winner (rightCut P I) c cs]

theorem two (P : List ℚ) (I : Span) (cs : List Cut) :
    (winners P I cs).length≤2 ∧ winners P I cs⊆cs := by
  cases cs with
  | nil => simp [winners]
  | cons c cs =>
    refine ⟨le_rfl,?_⟩
    simpa [winners] using And.intro (win (leftCut P I) c cs).1 (win (rightCut P I) c cs).1

theorem minimal_ends (P : List ℚ) (I : Span) (cs : List Cut) :
    (∀ c∈winners P I cs, x∈Fiber.interval (slab P I c)) ↔
      ∀ c∈cs, x∈Fiber.interval (slab P I c) := by
  constructor
  · cases cs with
    | nil => simp
    | cons c cs =>
      rw [winners,List.forall_mem_cons,List.forall_mem_singleton]
      rintro ⟨h₁,h₂⟩ d hd
      have ha := (win (leftCut P I) c cs).2 d hd
      have hb := neg_le_neg_iff.mp ((win (rightCut P I) c cs).2 d hd)
      exact ⟨le_trans (by exact_mod_cast ha) h₁.1,le_trans h₂.2 (by exact_mod_cast hb)⟩
  exact fun h c hc => h c ((two P I cs).2 hc)

end Kasumi.RawRank
#print axioms Kasumi.RawRank.win
#print axioms Kasumi.RawRank.two
#print axioms Kasumi.RawRank.minimal_ends
