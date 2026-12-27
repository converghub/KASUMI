import ConditionPinned
import ConditionExtrema

/-! Every compatible real product corresponds to a physical flow in the modeled class with the same observations, in both directions. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : Data} {P : List Device} {f : Device}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)

def Measured (o : Data) (P : List Device) (A : Train a) :=
  FitsScan D g y₀ α A o.n o.s o.ε (realRow o.raw) ∧ ∀ f ∈ P, Match A f

def LegalProduct (o : Data) (P : List Device) (x : ℝ) :=
  Legal (matrices o) (tests o P) (limitsQ o) x

theorem plain_iff (h : Basis o a) :
    x ∈ Fiber.interval (limitsQ o) ∧ Fiber.Fits (matrices o) x ↔
      Slice a o.n o.s o.ε (realRow o.raw) x := by
  have hn := h.length
  rw [restrict (by omega) h.sample,←system_iff,←exact_system o h.model]
  have hl := congrArg Prod.fst (limits_cast o h.model)
  have hu := congrArg Prod.snd (limits_cast o h.model)
  simp only [Cut.br,start] at hl hu
  rw [Fiber.interval,hl,hu]
  rfl

theorem pinned_of_fits (h : Basis o a)
    (hs : FitsScan D g y₀ α A o.n o.s o.ε (realRow o.raw)) : Pinned o A (Buried.product A) := by
  have hh := (prefix_iff D g y₀ α h.sample h.count hs.1).mp hs.2.1
  exact ⟨hs.1,by rw [row_exact o h.model];exact coeff_put hs.1 _ hh⟩

theorem legal_iff (h : Basis o a) (P : List Device) (x : ℝ) :
    LegalProduct o P x ↔ ∃ A : Train a, Measured D g y₀ α o P A ∧ x=Buried.product A := by
  have hn := h.length
  have he := (plain_iff (x:=x) h).trans
    (slice_iff D g y₀ α (by omega) h.sample h.count)
  constructor
  · rintro ⟨hx,hf,hb⟩
    obtain ⟨A,hh,hp⟩ := he.mp ⟨hx,hf⟩
    rw [hp] at hb
    exact ⟨A,⟨hh,(readings (pinned_of_fits D g y₀ α h hh) P).mp hb⟩,hp⟩
  rintro ⟨A,⟨hh,hb⟩,hp⟩
  obtain ⟨hx,hf⟩ := he.mpr ⟨A,hh,hp⟩
  rw [hp] at hx hf ⊢
  exact ⟨hx,hf,(readings (pinned_of_fits D g y₀ α h hh) P).mpr hb⟩

theorem possible_iff (h : Basis o a) (P : List Device) :
    Possible (matrices o) (tests o P) (limitsQ o) ↔
      ∃ A : Train a, Measured D g y₀ α o P A := by
  constructor
  · rintro ⟨x,hx,hh⟩
    obtain ⟨A,ha,_⟩ := (legal_iff D g y₀ α h P x).mp ⟨hx,hh⟩
    exact ⟨_,ha⟩
  rintro ⟨A,ha⟩
  exact ⟨_,(legal_iff D g y₀ α h P _).mpr ⟨A,ha,rfl⟩⟩

theorem enters_table (h : Basis o a) (hA : Measured D g y₀ α o P A) :
    LegalProduct o P (Buried.product A) :=
  (legal_iff D g y₀ α h P _).mpr ⟨A,hA,rfl⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.plain_iff
#print axioms Kasumi.Condition.pinned_of_fits
#print axioms Kasumi.Condition.legal_iff
#print axioms Kasumi.Condition.possible_iff
#print axioms Kasumi.Condition.enters_table
