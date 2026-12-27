import ConditionAnyHistory

/-! Conditioned on actual readings, two directed bands always suffice. This includes infeasible datasets and uses no strict monotonicity or unique active constraint. -/
namespace Kasumi.Condition
open Cut Fiber

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}

def Down (L : System n) (b : Band) (x : ℝ) := Fits L x ∧ b.lo≤E b.p x
def Up (L : System n) (b : Band) (x : ℝ) := Fits L x ∧ E b.p x≤b.hi

def Stronger {α : Type} (X : α → ℝ → Prop) (f g : α) := ∀ x, X f x → X g x

theorem strongest {α : Type} (X : α → ℝ → Prop) (P : List α) (hn : P≠[])
    (ht : ∀ f∈P, ∀ g∈P, Stronger X f g ∨ Stronger X g f) :
    ∃ f∈P, ∀ g∈P, Stronger X f g := by
  induction P with
  | nil => contradiction
  | cons f P ih =>
    by_cases hh : P=[]
    · subst P; exact ⟨f,List.mem_cons_self,by simp [Stronger]⟩
    obtain ⟨g,hg,hs⟩ := ih hh fun a ha b hb => ht _ (List.mem_cons_of_mem _ ha)
      _ (List.mem_cons_of_mem _ hb)
    rcases ht _ List.mem_cons_self _ (List.mem_cons_of_mem _ hg) with h|h
    · refine ⟨f,List.mem_cons_self,?_⟩
      intro t h₀ x hx
      rcases List.mem_cons.mp h₀ with rfl|hm
      · exact hx
      exact hs _ hm x (h x hx)
    refine ⟨g,List.mem_cons_of_mem _ hg,?_⟩
    exact List.forall_mem_cons.mpr ⟨h,hs⟩

theorem down_chain (hw : RightWay L S) (f : Band) (hf : f∈S) (g : Band) (hg : g∈S) :
    Stronger (Down L) f g ∨ Stronger (Down L) g f := by
  by_cases h : Stronger (Down L) f g
  · exact .inl h
  unfold Stronger at h
  push_neg at h
  obtain ⟨x,⟨hx,hf'⟩,hn⟩ := h
  right
  rintro y ⟨hy,hg'⟩
  rcases le_total y x with h|h
  · exact ⟨hy,hf'.trans (hw f hf hy hx h)⟩
  exact (hn ⟨hx,hg'.trans (hw g hg hx hy h)⟩).elim

theorem up_chain (hw : RightWay L S) (f : Band) (hf : f∈S) (g : Band) (hg : g∈S) :
    Stronger (Up L) f g ∨ Stronger (Up L) g f := by
  by_cases h : Stronger (Up L) f g
  · exact .inl h
  unfold Stronger at h
  push_neg at h
  obtain ⟨x,⟨hx,hf'⟩,hn⟩ := h
  right
  rintro y ⟨hy,hg'⟩
  rcases le_total x y with h|h
  · exact ⟨hy,(hw f hf hx hy h).trans hf'⟩
  exact (hn ⟨hx,(hw g hg hy hx h).trans hg'⟩).elim

theorem two_support (hw : RightWay L S) (hn : S≠[]) :
    ∃ f∈S, ∃ g∈S, ∀ x, Allow L S x ↔ Allow L [f,g] x := by
  obtain ⟨f,hf,hlo⟩ := strongest _ S hn (down_chain hw)
  obtain ⟨g,hg,hhi⟩ := strongest _ S hn (up_chain hw)
  refine ⟨f,hf,g,hg,fun x => ?_⟩
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx,by simp [h f hf,h g hg]⟩
  rintro ⟨hx,h⟩
  have h₁ : Down L f x := ⟨hx,(h _ List.mem_cons_self).1⟩
  have h₂ : Up L g x := ⟨hx,(h g (by simp)).2⟩
  exact ⟨hx,fun b hb => ⟨(hlo b hb x h₁).2,(hhi b hb x h₂).2⟩⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.strongest
#print axioms Kasumi.Condition.down_chain
#print axioms Kasumi.Condition.up_chain
#print axioms Kasumi.Condition.two_support
