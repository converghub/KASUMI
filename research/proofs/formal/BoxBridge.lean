import BoxRadius

/-! When one can change the load without amplifying either response and all intermediate responses are attained, the balance-constrained optimum is physically attainable. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

def fiber (D : Set α) (u : α → ℝ) (x : ℝ) := {p | p∈D ∧ u p=x}

def Reach (D : Set α) (u f : α → ℝ) (q x : ℝ) := ∀ p∈D, ∃ z∈fiber D u x,
  |f p-f z|≤|u p-x| ∧ |(q*u p-f p)-(q*x-f z)|≤|u p-x|

def Filled (D : Set α) (u f : α → ℝ) (x : ℝ) (e : Span ℝ) :=
  Exact (fiber D u x) f e ∧ ∀ y∈Icc e.lo e.hi, ∃ v∈fiber D u x, f v=y

def contact (q : K) (C : Limits K) (r x bottom : K) := max bottom (split q C r x)

variable (ht : Reach D u f q x) (he : Filled D u f x e)

include P ht he
theorem load_live (hw : Window q r C x) :
    C.heat.hi-r≤e.hi ∧ q*x-C.work.lo-r≤e.hi ∧
    e.lo≤C.heat.lo+r ∧ e.lo≤q*x-C.work.hi+r := by
  have hh := (coverage P.load).mpr hw.guard
  have h₁ (p : α) (hp : p∈D) :
      f p-r≤e.hi ∧ q*x-(q*u p-f p)-r≤e.hi ∧
      e.lo≤f p+r ∧ e.lo≤q*x-(q*u p-f p)+r := by
    obtain ⟨v,hv,hf,hg⟩ := ht p hp
    have hu := he.1.encloses v hv
    obtain ⟨h₂,h₃⟩ := abs_le.mp (hf.trans (hh p hp))
    obtain ⟨h₄,h₅⟩ := abs_le.mp (hg.trans (hh p hp))
    exact ⟨by linarith only [hu.2,h₃],by linarith only [hu.2,h₄],
      by linarith only [hu.1,h₂],by linarith only [hu.1,h₅]⟩
  obtain ⟨a,ha,ea⟩ := P.heat.high
  obtain ⟨b,hb,eb⟩ := P.heat.low
  obtain ⟨c,hc,ec⟩ := P.work.high
  obtain ⟨d,hd,ed⟩ := P.work.low
  rw [←ea,←eb,←ec,←ed]
  exact ⟨(h₁ a ha).1,(h₁ d hd).2.1,(h₁ b hb).2.2.1,(h₁ c hc).2.2.2⟩

theorem realization (h : coherent q C≤r) (hw : Window q r C x) :
    ∃ p∈D, u p=x ∧ f p=contact q C r x e.lo ∧ Common D u f q (u p) (f p) (q*u p-f p) r := by
  have hx := load_live P ht he hw
  have hl := max_le hx.1 hx.2.1
  obtain ⟨p,⟨hp,ep⟩,h₁⟩ := he.2 (contact q C r x e.lo)
    ⟨le_max_left _ _,max_le (feasible he.1) hl⟩
  refine ⟨p,hp,ep,h₁,?_⟩
  rw [ep,h₁]
  have hu := divide P h hw
  have hs := (coverage P.heat).mp hu.2.1
  have hv := (coverage P.work).mp hu.2.2
  rw [Common,coverage P.heat,coverage P.work,contact]
  refine ⟨hu.1,⟨hs.1.trans (le_max_right _ _),max_le hx.2.2.1 hs.2⟩,?_,?_⟩
  · rw [le_sub_comm]
    exact max_le (by linarith only [hx.2.2.2]) (by linarith only [hv.1])
  exact (sub_le_sub_left (le_max_right _ _) _).trans hv.2

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.load_live
#print axioms Kasumi.PressureBox.realization
