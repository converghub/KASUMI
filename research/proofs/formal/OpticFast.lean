import OpticCache

/-! Three precision decisions can reuse the same cached oracle and are definitionally equivalent after substitution. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}
variable {hi : I.ok=true} {p : ℚ} {Z : ℚ × ℚ}
variable (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)

def search (N k : ℕ) (G : ℕ → ℚ → Bool) (p e : ℚ) :=
  (List.range' N (k+1-N)).find? fun i => G i (e+drift i p)

def onGrid (N k : ℕ) (G : ℕ → ℚ → Bool) (j : ℕ) :=
  (search N k G (quantum j) 0).isSome

def checkPort (N : ℕ) (G : ℕ → ℚ → Bool) (j : ℕ) :=
  G (N+1) (Lobe.error N (quantum j))

variable {G : ℕ → ℚ → Bool}
variable (hv : valid I R₀=true)

include hv in
theorem plain (hf : G=goes I R₀) (hi' : I.n+2≤ i) :
    ∃ j, ∀ l, G i (quantum l)=true ↔ j≤l := by
  obtain ⟨_,ht⟩ := applies I R₀ hv
  rw [hf]
  exact precision ht hi'

theorem analogue (hf : G=goes I R₀) :
    ∃ j, ∀ l, onGrid (I.n+2) (picked I R₀ hv) G l=true ↔ j≤l := by
  rw [hf]
  exact raw_precision I R₀ hv

include hv in
theorem stable (hf : G=goes I R₀) :
    ∃ j, ∀ l, checkPort (I.n+1) G l=true ↔ j≤l := by
  rw [hf]
  exact Lobe.usable I R₀ hv

theorem replace_minimal (P Q : ℕ → Bool) (h : P=Q) (hp : EventuallyOn P)
    (hq : EventuallyOn Q) : minimal P hp=minimal Q hq := by subst Q;rfl

def budgetBits (G : ℕ → ℚ → Bool) (hf : G=goes I R₀) (i : ℕ) (hi' : I.n+2≤ i) :=
  minimal (fun j => G i (quantum j)) (stop (plain I R₀ hv hf hi'))

def meterBits (G : ℕ → ℚ → Bool) (hf : G=goes I R₀) :=
  minimal (onGrid (I.n+2) (picked I R₀ hv) G) (stop (analogue I R₀ hv hf))

def correctedBits (G : ℕ → ℚ → Bool) (hf : G=goes I R₀) :=
  minimal (checkPort (I.n+1) G) (stop (stable I R₀ hv hf))

theorem precision_equal (G : ℕ → ℚ → Bool) (hf : G=goes I R₀) (hi' : I.n+2≤ i) :
    budgetBits I R₀ hv G hf i hi'=bits I R₀ hv i hi' ∧
    meterBits I R₀ hv G hf=rawBits I R₀ hv ∧
    correctedBits I R₀ hv G hf=Lobe.exponent I R₀ hv := by
  subst G
  exact ⟨rfl,rfl,rfl⟩

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.plain
#print axioms Kasumi.Buried.Moment.Higher.Optic.analogue
#print axioms Kasumi.Buried.Moment.Higher.Optic.stable
#print axioms Kasumi.Buried.Moment.Higher.Optic.replace_minimal
#print axioms Kasumi.Buried.Moment.Higher.Optic.precision_equal
