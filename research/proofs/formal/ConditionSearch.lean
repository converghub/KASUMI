import ConditionMeasured

/-! The two biased searches retain all compatible real products in the returned box. Its endpoints may be outside the feasible region. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : Data} {P : List Device} {f : Device}
variable {l u : ℝ} {upper : Bool}

def edge (o : Data) (P : List Device) (k : ℕ) (upper : Bool) :=
  Cut.bisect (route (matrices o) (tests o P)) upper k (limitsQ o)

def productBox (o : Data) (P : List Device) (k : ℕ) : Cut.Box ℚ :=
  ((edge o P k false).1,(edge o P k true).2)

def output (o : Data) (P : List Device) (k : ℕ) : Cut.Box ℚ :=
  let J := productBox o P k
  (heatQ o J.2,heatQ o J.1)

theorem aimed (h : Basis o a) (hp : Okay a P)
    (he : Ends (matrices o) (tests o P) (limitsQ o) l u) (k : ℕ) (upper : Bool) :
    Cut.Bracket (start a o.n o.s o.ε (realRow o.raw)) (if upper then u else l)
      k (Cut.br (edge o P k upper)) := by
  rw [←limits_cast o h.model]
  exact bracket (oriented h hp) he k upper

theorem product_cover (h : Basis o a) (hp : Okay a P) (k : ℕ)
    (ha : LegalProduct o P x) : x∈Fiber.interval (productBox o P k) := by
  obtain ⟨l,u,he⟩ := ends (oriented h hp) (I:=limitsQ o) ⟨_,ha⟩
  have hh := (he.exact x).mp ha
  exact ⟨(aimed h hp he k false).lower.trans hh.1,hh.2.trans (aimed h hp he k true).upper⟩

theorem readout (h : Basis o a) (P : List Device) (k : ℕ) :
    Cut.br (output o P k) =
      (heat a o.n o.s o.t (realRow o.raw) (Cut.br (edge o P k true)).2,
       heat a o.n o.s o.t (realRow o.raw) (Cut.br (edge o P k false)).1) := by
  simp only [output,productBox,Cut.br,heat_cast o h.model]

end Kasumi.Condition
#print axioms Kasumi.Condition.aimed
#print axioms Kasumi.Condition.product_cover
#print axioms Kasumi.Condition.readout
