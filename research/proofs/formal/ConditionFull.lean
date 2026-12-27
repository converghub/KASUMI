import ConditionTotal

/-! The inference covers the full lower-order history of any realization of the supplied prefix. This realization is only a quantified witness in the theorem. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV
open Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {f : Device}
variable {grid : List ℚ} {η : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {r : Summary}

def Observed (o : PressureScan.Data) (P : List Device) (d : History a (o.n-1)) (A : Train a) :=
  record D g y₀ α L hL o.n (jets o.n P) (epochs P) (box (widths P)) A d (centers o.n P)

theorem history_total (hr : compute (plain o) P grid η=some r) :
    ∃ a, Basis o a ∧ Okay a P ∧ ∀ T : Train a,
      Agrees D g y₀ α T o.s o.n (realRow o.raw) →
      Guarantee D g y₀ α L hL o grid η r
        (Observed D g y₀ α L hL o P (history D g y₀ α L hL T (o.n-1))) := by
  obtain ⟨a,h,hp,hh⟩ := prefix_total D g y₀ α L hL hr
  refine ⟨a,h,hp,fun T hT => ?_⟩
  have he : MeasuredPrefix (a:=a) D g y₀ α o P=
      Observed D g y₀ α L hL o P (history D g y₀ α L hL T (o.n-1)) :=
    funext fun _ => propext ((unrestricted D g y₀ α h).symm.trans
      (record_iff D g y₀ α L hL h hp hT))
  exact he ▸ hh

theorem identified_history (h : Basis o a) (hA : MeasuredPrefix D g y₀ α o P A)
    (hB : MeasuredPrefix D g y₀ α o P B) :
    history D g y₀ α L hL A (o.n-1)=history D g y₀ α L hL B (o.n-1) :=
  (before D g y₀ α L hL h hB.2.1).mp hA.2.1

end Kasumi.Condition
#print axioms Kasumi.Condition.history_total
#print axioms Kasumi.Condition.identified_history
