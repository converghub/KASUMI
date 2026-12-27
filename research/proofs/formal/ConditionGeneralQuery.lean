import ConditionRestart

/-! Recover the upper endpoint bracket from the reported upper product and the known lower bracket width. Every subsequent rational query reuses both searches. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

def restored (r : Summary) : Cut.Box ℚ :=
  (r.products.2-width r.finding.window,r.products.2)

def Located (o : PressureScan.Data) (S : List Band) (r : Summary) :=
  Refinement (matrices o) S (limitsQ o) r.finding.window (restored r)

theorem recover_box (he : Extremes o S l u) (grid : List ℚ) (η : ℚ) :
    restored (broadResult o S grid η)=endBox o S (roundsQ o η) true := by
  let k := roundsQ o η
  have h₁ := (reach_box he.lower k).width
  have h₂ := (reach_box he.upper k).width
  have hw : width (endBox o S k false)=width (endBox o S k true) := by
    have hu : (width (endBox o S k false):ℝ)=(width (endBox o S k true):ℝ) := by
      rw [Fiber.width,Fiber.width,Rat.cast_sub,Rat.cast_sub]
      exact h₁.trans h₂.symm
    exact_mod_cast hu
  change ((endBox o S k true).2-width (endBox o S k false),(endBox o S k true).2)=_
  rw [hw,Fiber.width,sub_sub_cancel]

theorem located_result (hr : broadSolve o S grid η=some (some r)) : Located o S r := by
  obtain ⟨rfl,a,h⟩ := broad_built hr
  obtain ⟨l,u,he⟩ := envelope h.feasible
  have hv : (0:ℝ)≤(Cut.br (limitsQ o)).1 := by
    rw [limits_cast o h.base.model]
    exact (floor_pos a o.n).le.trans (le_max_left _ _)
  rw [Located,recover_box he]
  refine ⟨h.feasible,?_,?_,fun _ _ hx => ⟨reaches hx.lower _,reaches hx.upper _⟩⟩
  · have hl : (0:ℝ)≤(endBox o S (roundsQ o η) false).1 :=
      hv.trans (reach_box he.lower _).left
    exact_mod_cast hl
  have hu : (0:ℝ)≤(endBox o S (roundsQ o η) true).1 :=
    hv.trans (reach_box he.upper _).left
  exact_mod_cast hu

def askAny (hr : broadSolve o S grid η=some (some r)) (R : ℚ) : Decision :=
  if hR : R<0 then ⟨.gt,0⟩
  else if hv : 0<amount o then
    resumeGap (matrices o) S (limitsQ o) r.finding.window (restored r) (2*R/amount o)
      (located_result hr) (div_nonneg (mul_nonneg (by norm_num) (not_lt.mp hR)) hv.le)
  else if R=0 then ⟨.eq,0⟩ else ⟨.lt,0⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.recover_box
#print axioms Kasumi.Condition.located_result
