import BuriedWeakJoint

/-! An exact minimax radius over actual trains consistent with the observations. The loss is the sum of absolute errors in irreversible heating, signed work, and the gap from a fixed comparison datum. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable (P : Setup) (a : Range) (ξ : ℝ) (B : Rect) (r : ℝ) {t₀ t₁ : ℝ} (i : I)
    {n : ℕ} (s ε : Fin n → ℝ)

def fitsCurrents (t₀ t₁ : ℝ) (T : Train a) :=
  T.points.length = n ∧ ∀ k, |s k - signal P T ξ B r t₀ t₁ i .internal k.val| ≤ ε k

def accountingError (ξ t E Q C G : ℝ) (T : Train a) :=
  |Q-totalShock P T ξ B 0 t| + |C-totalRev P T ξ B 0 t| +
    |G-comparisonGap P T ξ B E t|

def predictQ (t : ℝ) := area B*estimatedHeat P a i s ε t
def predictC (t : ℝ) := area B*estimatedWork P a i s ε t
def predictG (t E : ℝ) :=
  estimateGap B n t E (estimatedHeat P a i s ε t) (estimatedWork P a i s ε t)
def accountingRadius (t : ℝ) := 2*area B*totalRadius P a i s ε t

theorem finite_data {T : Train a} (he : T.points.length = n) :
    ∃ p : Fin n → ℝ, T.points=List.ofFn p := by
  subst n
  exact ⟨T.points.get,(List.ofFn_get T.points).symm⟩

variable (E : ℝ) (hy : t ∈ times a) (hc : Continuous P.b)
include hy hc

theorem ledger_error {T : Train a} {p : Fin n → ℝ} (hT : T.points=List.ofFn p)
    (Q C G : ℝ) :
    accountingError P a B ξ t E Q C G T = entryError B t E Q C G p := by
  obtain ⟨h₁,h₂,_,h₃⟩ := total_values P T ξ B hy hc hT
  rw [accountingError,h₁,h₂,comparisonGap,h₃]
  rfl

variable (hr : r^2=1) (ht : t₀ < t₁) (hj : Icc t₀ t₁ ⊆ times a) (hb : OpenRect B)
include hr ht hj hb

theorem accounting_bound {T : Train a} (hf : fitsCurrents P a ξ B r i s ε t₀ t₁ T) :
    accountingError P a B ξ t E (predictQ P a B i s ε t) (predictC P a B i s ε t)
      (predictG P a B i s ε t E) T ≤ accountingRadius P a B i s ε t := by
  obtain ⟨p,hp⟩ := finite_data a hf.1
  have hw := total_bound P a ξ B r i s ε hc hr ht hj hb hy (p:=p) ⟨T,hp,hf.2⟩
  rw [ledger_error P a ξ B E hy hc hp]
  exact (entry_bound B t E _ _ p).trans
    (mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num) (area_nonnegative B)))

theorem accounting_minimax (h : ∀ k, compatible a P.L i (s k) (ε k)) :
    IsLeast {R : ℝ | ∃ Q C G : ℝ, ∀ T : Train a, fitsCurrents P a ξ B r i s ε t₀ t₁ T →
      accountingError P a B ξ t E Q C G T ≤ R} (accountingRadius P a B i s ε t) := by
  refine ⟨⟨_,_,_,fun _ hf => accounting_bound P a ξ B r i s ε E hy hc hr ht hj hb hf⟩,?_⟩
  rintro R ⟨Q,C,G,hR⟩
  have he (p : Fin n → ℝ) (hp : ∀ k, feasible a P.L i (s k) (ε k) (p k)) :
      entryError B t E Q C G p ≤ R := by
    obtain ⟨T,hT,hf⟩ := (possible_iff P a ξ B r i s ε hc hr ht hj hb p).mpr hp
    rw [←ledger_error P a ξ B E hy hc hT]
    exact hR T ⟨by rw [hT,List.length_ofFn],hf⟩
  have hl := he _ (lower_feasible P a i s ε h)
  have hu := he _ (upper_feasible P a i s ε h)
  have hd := entry_lower B t E Q C G (lowerList P a i s ε) (upperList P a i s ε)
  rw [extent_of_totals] at hd
  unfold accountingRadius
  linarith

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.finite_data
#print axioms Kasumi.BuriedWeak.ledger_error
#print axioms Kasumi.BuriedWeak.accounting_bound
#print axioms Kasumi.BuriedWeak.accounting_minimax
