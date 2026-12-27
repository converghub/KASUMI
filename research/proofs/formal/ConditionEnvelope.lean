import ConditionTree
import ConditionBarriers

/-! The exact extrema exist and hit polynomial barriers even when the admissible products omit every interior point. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

structure Extreme (L : System n) (S : List Band) (I : Box ℚ) (right : Bool) (x : ℝ) : Prop where
  legal : Legal L S I x
  optimal : ∀ y, Legal L S I y → if right then y≤x else x≤y

structure Envelope (L : System n) (S : List Band) (I : Box ℚ) (l u : ℝ) : Prop where
  lower : Extreme L S I false l
  upper : Extreme L S I true u

theorem between_extrema (h : Envelope L S I l u) (hx : Legal L S I x) : x∈Set.Icc l u :=
  ⟨h.lower.optimal x hx,h.upper.optimal x hx⟩

theorem ordered (h : Envelope L S I l u) : l≤u := (between_extrema h h.lower.legal).2

theorem envelope (h : Possible L S I) : ∃ l u, Envelope L S I l u := by
  have hc : IsCompact {x | Legal L S I x} :=
    isCompact_Icc.inter_right ((closed_system L).inter (closed_test S))
  have hn : {x | Legal L S I x}.Nonempty := by
    obtain ⟨x,hx,ha⟩ := h
    exact ⟨x,hx,ha⟩
  obtain ⟨l,hl,h₁⟩ := hc.exists_isLeast hn
  obtain ⟨u,hu,h₂⟩ := hc.exists_isGreatest hn
  exact ⟨l,u,⟨hl,fun _ hx => h₁ hx⟩,⟨hu,fun _ hx => h₂ hx⟩⟩

theorem extreme_hit (h : Extreme L S I right x) : Hit (barriers L S I) x := by
  by_contra hn
  have ht : {y | Legal L S I y} ∈ 𝓝 x := interior_of_miss h.legal hn
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ht
  cases right with
  | false =>
    have hx : x-r/2 ∈ Metric.ball x r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    have hy : x≤x-r/2 := h.optimal _ (hb hx)
    linarith
  | true =>
    have hx : x+r/2 ∈ Metric.ball x r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    have hy : x+r/2≤x := h.optimal _ (hb hx)
    linarith

theorem restrict_extreme (h : Extreme L S I right x) (hj : x∈interval J)
    (hh : interval J⊆interval I) : Extreme L S J right x :=
  ⟨⟨hj,h.legal.2⟩,fun y hy => h.optimal y ⟨hh hy.1,hy.2⟩⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.between_extrema
#print axioms Kasumi.Condition.ordered
#print axioms Kasumi.Condition.envelope
#print axioms Kasumi.Condition.extreme_hit
#print axioms Kasumi.Condition.restrict_extreme
