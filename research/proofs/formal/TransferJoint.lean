import TransferProgram

/-! Exact feasibility of a uniform six-component guarantee on the shock train and the finite volume row. No exact or approximate reference trajectory is an argument to the algorithm. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

variable {o e : ℝ}
variable {F : Subfield ℝ}
variable {q : ι → Channel ℝ}
variable {B₀ r₀ d₀ e₀ : ℚ}
variable {m : ℕ} {P : Fin m → Channel ℚ}
open Ray
open Kasumi.PressureScan Kasumi.BuriedFV
variable (D₀ : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {H : List ℝ} {τ : Fin m → ℝ} {t₀ : ℚ}

theorem permit (ha : a.lo<a.hi) (hn : 2≤n+1) (hB : (B₀:ℝ)=base a)
    (hD : (d₀:ℝ)=depthOf a) (h : Valid (liftAll P)) (hτ : ∀ i, 0≤τ i)
    (hs : Schedule a H) (ht : (t₀:ℝ)=H.sum) (r : ℚ) :
    heatOrder n B₀ d₀ t₀ r P ≠ .gt ↔
      ∃ Z, uniform D₀ g y₀ α L hL a (n+1) (hear a (n+1) (liftAll P)) τ
        (box (errors (liftAll P))) H r Z := by
  have hp : 0≤t₀ := by exact_mod_cast (allowed_time hs).1.trans_eq ht.symm
  rw [joint D₀ g y₀ α L hL ha hn (channels h _ _) (box_noise (e:=errors (liftAll P)) h.error) hτ hs,
    rel_le (exact hn hB hD h hp r),ht]
  rfl

theorem reject (ha : a.lo<a.hi) (hn : 2≤n+1) (hB : (B₀:ℝ)=base a)
    (hD : (d₀:ℝ)=depthOf a) (h : Valid (liftAll P)) (hτ : ∀ i, 0≤τ i)
    (hs : Schedule a H) (ht : (t₀:ℝ)=H.sum) (r : ℚ) :
    heatOrder n B₀ d₀ t₀ r P = .gt ↔
      ∀ Z, ¬uniform D₀ g y₀ α L hL a (n+1) (hear a (n+1) (liftAll P)) τ
        (box (errors (liftAll P))) H r Z := by
  simpa only [not_not,not_exists] using
    (permit D₀ g y₀ α L hL ha hn hB hD h hτ hs ht r).not

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.permit
#print axioms Kasumi.Buried.Moment.Higher.Transfer.reject
