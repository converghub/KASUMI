import InteriorRankFiber

/-! Exact information criterion for every permutation-invariant decision problem. The proof transfers one rule using the very same simulated full vector for every possible truth in a cell. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable {S : Set (Fin n)} {Y : Type*} {A : (Fin n → ℝ) → Y → Prop}

def SymmetricGoal (A : (Fin n → ℝ) → Y → Prop) :=
  ∀ f g : Fin n → ℝ, (List.ofFn f).Perm (List.ofFn g) → ∀ y, A f y → A g y

def Raw (d : ℝ) (A : (Fin n → ℝ) → Y → Prop) :=
  ∃ F : (Fin n → ℝ) → (Fin n → ℝ) → Y, ∀ f v, Covers d f v → A f (F (moments f) v)

def Reduced (S : Set (Fin n)) (d : ℝ) (A : (Fin n → ℝ) → Y → Prop) :=
  ∃ G : (Fin n → ℝ) → (S → ℝ) → Y, ∀ f v₀, Reports d f v₀ → A f (G (moments f) v₀)

theorem read_all (hr : Reduced S d A) : Raw d A := by
  obtain ⟨G,hG⟩ := hr
  exact ⟨fun w v => G w (fun i => ordered v i),fun f v h => hG f _ (measured_ranks S h)⟩

theorem decision (hd : 0≤d) (hs : Retains S d) (ha : SymmetricGoal A) :
    Raw d A ↔ Reduced S d A := by
  refine ⟨?_,read_all⟩
  rintro ⟨F,hF⟩
  refine ⟨fun w v₀ => F w (imitate d w v₀),fun f v₀ h => ?_⟩
  have he := hF _ _ (simulate hd hs (belongs h))
  rw [ordered_moments] at he
  exact ha _ _ (ordered_list f) _ he

def replicateRanks (d : ℝ) (f v : Fin n → ℝ) := ∀ i, |ordered f i-v i|≤d

theorem replicate_symmetric (d : ℝ) : SymmetricGoal (replicateRanks (n:=n) d) := by
  intro f g hp v h
  rw [replicateRanks,←ordered_perm hp]
  exact h

theorem replicate_raw (d : ℝ) : Raw d (replicateRanks (n:=n) d) :=
  ⟨fun _ v => ordered v,fun _ _ h => ordered_error h.2.2⟩

theorem replicate_iff (hd : 0≤d) : Reduced S d (replicateRanks d) ↔ Retains S d := by
  refine ⟨?_,fun h => (decision hd h (replicate_symmetric d)).mp (replicate_raw d)⟩
  rintro ⟨G,hG⟩ f g hf hg hx hy hm he i
  obtain ⟨v₀,h₁,h₂⟩ := midpoint he hf hg hx hy
  have hu := hG f v₀ h₁ i
  have hv := hG g v₀ h₂ i
  rw [ordered_self hf,hm,abs_le] at hu
  rw [ordered_self hg,abs_le] at hv
  rw [travel,abs_le]
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

theorem universal_iff (hd : 0≤d) :
    (∀ (W : Type) (P : (Fin n → ℝ) → W → Prop), SymmetricGoal P → (Raw d P ↔ Reduced S d P))
    ↔ Retains S d := by
  refine ⟨fun h => (replicate_iff hd).mp ?_,fun h _ _ hP => decision hd h hP⟩
  exact (h _ _ (replicate_symmetric d)).mp (replicate_raw d)

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.read_all
#print axioms Kasumi.InteriorRank.decision
#print axioms Kasumi.InteriorRank.replicate_symmetric
#print axioms Kasumi.InteriorRank.replicate_raw
#print axioms Kasumi.InteriorRank.replicate_iff
#print axioms Kasumi.InteriorRank.universal_iff
