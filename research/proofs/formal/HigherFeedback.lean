import HigherSingle

/-! The readout policy may use the entire observed history, repeat a probe, and receive a fresh adversarial reading each time. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {F : ι → Jet} {U : Set (ι → ℝ)} {e : ι → ℝ}

open Kasumi.PressureScan Kasumi.BuriedFV
variable {τ m : ι → ℝ} {r t : ℝ} {H : List ℝ} {d : History a (N-1)}
variable (D₀ : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

abbrev Plan (a : Range) (N : ℕ) (ι : Type) := History a (N-1) → List ℝ → ι

def trace (A : Plan a N ι) (d : History a (N-1)) (m : ι → ℝ) : ℕ → List ℝ
  | 0 => []
  | n+1 =>
    let z := trace A d m n
    m (A d z)::z

inductive Legal (A : Plan a N ι) (d : History a (N-1)) (x e : ι → ℝ) : ℕ → List ℝ → Prop
  | nil : Legal A d x e 0 []
  | next {n z r} : Legal A d x e n z →
      |x (A d z)-r|≤e (A d z) → Legal A d x e (n+1) (r::z)

theorem realize {x m : ι → ℝ} (hh : x-m∈box e)
    (A : Plan a N ι) (d : History a (N-1)) (n : ℕ) :
    Legal A d x e n (trace A d m n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .next ih (hh _)

theorem last {x : ι → ℝ} {z : List ℝ} {i : ι}
    (hh : Legal (a:=a) (N:=N) (fun _ _ => i) d x e (n+1) z) :
    |x i-z.headD 0| ≤ e i := by
  cases hh with
  | next _ h => exact h

def reliable (a : Range) (N : ℕ) (F : ι → Jet) (τ e : ι → ℝ) (H : List ℝ)
    (n : ℕ) (r : ℝ) (A : Plan a N ι) (Z : History a (N-1) → List ℝ → Components) :=
  ∀ T : Train a, T.points.length=N → ∀ z, Legal A (history D₀ g y₀ α L hL T (N-1))
    (sample D₀ g y₀ α F T τ) e n z →
    Within r (exactTerms D₀ α L hL g y₀ T H) (Z (history D₀ g y₀ α L hL T (N-1)) z)

theorem emulate {A : Plan a N ι} {Z : History a (N-1) → List ℝ → Components}
    (hZ : reliable D₀ g y₀ α L hL a N F τ e H n r A Z) :
    uniform D₀ g y₀ α L hL a N F τ (box e) H r (fun d m => Z d (trace A d m n)) := by
  rintro T d m ⟨hT,rfl,hm⟩
  exact hZ _ hT _ (realize hm _ _ _)

theorem repeat_one (i : ι) {Z : History a (N-1) → (Unit → ℝ) → Components}
    (hZ : uniform D₀ g y₀ α L hL a N (solo (F i)) (single (τ i))
      (box (single (e i))) H r Z) :
    reliable D₀ g y₀ α L hL a N F τ e H (n+1) r (fun _ _ => i)
      (fun d z => Z d (single (z.headD 0))) := by
  intro T hT z hz
  have hl := last hz
  exact hZ T _ _ ⟨hT,rfl,fun _ => hl⟩

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.realize
#print axioms Kasumi.Buried.Moment.Higher.last
#print axioms Kasumi.Buried.Moment.Higher.emulate
#print axioms Kasumi.Buried.Moment.Higher.repeat_one
