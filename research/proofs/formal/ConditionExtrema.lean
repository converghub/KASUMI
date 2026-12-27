import ConditionDecide

/-! Every nonempty conditional set of products is one closed interval. A repeated pressure and an isolated feasible product are permitted. -/
namespace Kasumi.Condition
open Cut Fiber

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {l u : ℝ}

theorem closed_system (L : System n) : IsClosed {x | Fits L x} := by
  have hd : {x | Fits L x} =
      ⋂ A ∈ L.map lr, ⋂ v : Vec ℝ n, {x : ℝ | 0≤ (1-x)*q A.1 v+x*q A.2 v} := by
    ext x
    simp only [Fits,Kind,allowed,Positive,Set.mem_setOf_eq,Set.mem_iInter,affine]
  rw [hd]
  exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
    isClosed_iInter (fun _ => isClosed_le continuous_const (by fun_prop))))

theorem closed_test (S : List Band) : IsClosed {x | ∀ b ∈ S, Holds b x} := by
  have hd : {x | ∀ b ∈ S, Holds b x} =
      ⋂ b ∈ S, (E b.p) ⁻¹' Set.Icc (b.lo:ℝ) (b.hi:ℝ) := by
    ext x; simp only [Holds,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_preimage]
  rw [hd]
  exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
    isClosed_Icc.preimage (continuous_E _)))

def Legal (L : System n) (S : List Band) (I : Box ℚ) (x : ℝ) :=
  x ∈ interval I ∧ Allow L S x

structure Ends (L : System n) (S : List Band) (I : Box ℚ) (l u : ℝ) : Prop where
  ordered : l≤u
  exact : ∀ x, Legal L S I x ↔ x ∈ Set.Icc l u

theorem ends (hw : RightWay L S) (h : Possible L S I) :
    ∃ l u, Ends L S I l u := by
  have hc : IsCompact {x | Legal L S I x} :=
    isCompact_Icc.inter_right ((closed_system L).inter (closed_test S))
  have hn : {x | Legal L S I x}.Nonempty := by
    obtain ⟨x,hx,ha⟩ := h
    exact ⟨x,hx,ha⟩
  obtain ⟨l,hl,h₁⟩ := hc.exists_isLeast hn
  obtain ⟨u,hu,h₂⟩ := hc.exists_isGreatest hn
  change Legal L S I l at hl
  change Legal L S I u at hu
  refine ⟨l,u,h₁ hu,fun x => ⟨fun hx => ⟨h₁ hx,h₂ hx⟩,fun hx => ?_⟩⟩
  exact ⟨⟨hl.1.1.trans hx.1,hx.2.trans hu.1.2⟩,convexity hw hl.2 hu.2 hx⟩

theorem least (h : Ends L S I l u) : Legal L S I l :=
  (h.exact _).mpr ⟨le_refl _,h.ordered⟩
theorem greatest (h : Ends L S I l u) : Legal L S I u :=
  (h.exact _).mpr ⟨h.ordered,le_refl _⟩

theorem resolves (hw : RightWay L S) (h : Ends L S I l u) :
    Resolves (routeR L S) (br I) l u := by
  have hl := least h
  have hu := greatest h
  refine ⟨hl.1.1,h.ordered,hu.1.2,?_⟩
  intro x hx hy
  have ht := directs hw x
  cases he : routeR L S x <;> rw [he] at ht
  · exact ht _ hl.2
  · exact (h.exact _).mp ⟨⟨hx,hy⟩,ht⟩
  exact ht _ hu.2

theorem bracket (hw : RightWay L S) (h : Ends L S I l u) (k : ℕ) (upper : Bool) :
    Bracket (br I) (if upper then u else l) k (br (bisect (route L S) upper k I)) := by
  rw [←search_cast]
  exact located (resolves hw h) k upper

end Kasumi.Condition
#print axioms Kasumi.Condition.closed_system
#print axioms Kasumi.Condition.closed_test
#print axioms Kasumi.Condition.ends
#print axioms Kasumi.Condition.least
#print axioms Kasumi.Condition.greatest
#print axioms Kasumi.Condition.resolves
#print axioms Kasumi.Condition.bracket
