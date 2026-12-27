import RealCenterCriterion

/-! After the split only one inequality remains on each side. The split value need not satisfy the data. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S P : List Band} {I : Box ℚ}
variable {x y z l u r : ℝ} {s t a b : ℚ} {i j : Bool} {d : Ordering}


def onLeft (I : Box ℚ) (a : ℚ) : Band := ⟨[1,0],I.1,a⟩
def onRight (I : Box ℚ) (a : ℚ) : Band := ⟨[1,0],a,I.2⟩

theorem left_legal : Legal L (onLeft I a::S) I x ↔ Legal L S I x ∧ x≤a := by
  simp only [Legal,Allow,interval,List.forall_mem_cons,Holds,onLeft,Set.mem_Icc]
  simp only [E,List.length_cons,List.length_nil,pow_zero,pow_one,Rat.cast_zero,Rat.cast_one,
    zero_mul,one_mul,add_zero,zero_add]
  tauto

theorem right_legal : Legal L (onRight I a::S) I x ↔ Legal L S I x ∧ (a:ℝ)≤x := by
  simp only [Legal,Allow,interval,List.forall_mem_cons,Holds,onRight,Set.mem_Icc]
  simp only [E,List.length_cons,List.length_nil,pow_zero,pow_one,Rat.cast_zero,Rat.cast_one,
    zero_mul,one_mul,add_zero,zero_add]
  tauto

def LeftPass (L : System n) (S : List Band) (I : Box ℚ) (t : ℚ)
    (u : ℝ) (a : ℚ) (f : ℝ → ℝ → Prop) :=
  ∃ x, Legal L (onLeft I a::S) I x ∧ f (bend (t:ℝ) u) x

def RightPass (L : System n) (S : List Band) (I : Box ℚ) (t : ℚ)
    (l : ℝ) (a : ℚ) (f : ℝ → ℝ → Prop) :=
  ∃ x, Legal L (onRight I a::S) I x ∧ f (bend (t:ℝ) x) l

theorem test_sides (hi : 0≤I.1) (ht : 0≤t)
    (hh : bend (t:ℝ) u<a ∧ bend (t:ℝ) (a:ℝ)<l) :
    (FitsCenter L S I t l u ↔ LeftPass L S I t u a (·≤·) ∨ RightPass L S I t l a (·≤·)) ∧
    (Inside L S I t l u ↔ LeftPass L S I t u a (·<·) ∨ RightPass L S I t l a (·<·)) := by
  have ha : ∀ z, Legal L (onLeft I a::S) I z → bend (t:ℝ) z<l := by
    intro z hz
    obtain ⟨h,hz'⟩ := left_legal.mp hz
    exact (bend_mono ht (nonneg hi h.1) hz').trans_lt hh.2
  have hb : ∀ z, Legal L (onRight I a::S) I z → bend (t:ℝ) u<z :=
    fun z hz => hh.1.trans_le (right_legal.mp hz).2
  constructor
  · constructor
    · rintro ⟨z,hz,h₁,h₂⟩
      rcases le_total z (a:ℝ) with h|h
      · exact Or.inl ⟨z,left_legal.mpr ⟨hz,h⟩,h₁⟩
      exact Or.inr ⟨z,right_legal.mpr ⟨hz,h⟩,h₂⟩
    rintro (⟨z,hz,h⟩|⟨z,hz,h⟩)
    · exact ⟨z,(left_legal.mp hz).1,h,(ha _ hz).le⟩
    exact ⟨z,(right_legal.mp hz).1,(hb _ hz).le,h⟩
  constructor
  · rintro ⟨z,hz,h₁,h₂⟩
    rcases le_total z (a:ℝ) with h|h
    · exact Or.inl ⟨z,left_legal.mpr ⟨hz,h⟩,h₁⟩
    exact Or.inr ⟨z,right_legal.mpr ⟨hz,h⟩,h₂⟩
  rintro (⟨z,hz,h⟩|⟨z,hz,h⟩)
  · exact ⟨z,(left_legal.mp hz).1,h,ha _ hz⟩
  exact ⟨z,(right_legal.mp hz).1,hb _ hz,h⟩

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.left_legal
#print axioms Kasumi.Condition.RealCenter.right_legal
#print axioms Kasumi.Condition.RealCenter.test_sides
