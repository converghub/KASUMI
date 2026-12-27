import ConditionGeneral

/-! Rational endpoint estimates for the general polynomial model recover a complete envelope of all compatible physical products. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {S : List Band} {P : List Device}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {l u t K : ℝ} {H : List ℝ}
variable (h : Basis o a) (he : Extremes o S l u)

def endBox (o : PressureScan.Data) (S : List Band) (k : ℕ) (right : Bool) :=
  reach (matrices o) S (limitsQ o) right k

def paired (o : PressureScan.Data) (S : List Band) (k : ℕ) : Cut.Box ℚ :=
  ((endBox o S k false).1,(endBox o S k true).2)

def signal (o : PressureScan.Data) (S : List Band) (k : ℕ) : Cut.Box ℚ :=
  let J := paired o S k
  (heatQ o J.2,heatQ o J.1)

include h
theorem pair_covers (k : ℕ) (ha : Conforms D g y₀ α o S A) :
    Buried.product A∈Fiber.interval (paired o S k) := by
  obtain ⟨l,u,h₀⟩ := extrema_of D g y₀ α h ha
  have hh := between_extrema h₀ ((conforms_iff D g y₀ α h S _).mpr ⟨A,ha,rfl⟩)
  exact ⟨(reach_box h₀.lower k).lower.trans hh.1,hh.2.trans (reach_box h₀.upper k).upper⟩

theorem signal_read (S : List Band) (k : ℕ) :
    Cut.br (signal o S k) =
      (heat a o.n o.s o.t (realRow o.raw) (Cut.br (endBox o S k true)).2,
       heat a o.n o.s o.t (realRow o.raw) (Cut.br (endBox o S k false)).1) := by
  simp only [signal,paired,Cut.br,heat_cast o h.model]

theorem broad_bracket {right : Bool} (hx : Extreme (matrices o) S (limitsQ o) right x)
    (k : ℕ) :
    Cut.Bracket (start a o.n o.s o.ε (realRow o.raw)) x k (Cut.br (endBox o S k right)) := by
  rw [←limits_cast o h.model]
  exact reach_box hx k

end Kasumi.Condition
#print axioms Kasumi.Condition.pair_covers
#print axioms Kasumi.Condition.signal_read
#print axioms Kasumi.Condition.broad_bracket
