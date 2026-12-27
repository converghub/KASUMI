import BuriedFVComplete

/-! Uncertainty in load, shock heat and work. The unconstrained centers need not satisfy the physical balance. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}

structure Span (K : Type) where
  lo : K
  hi : K

structure Limits (K : Type) where
  load : Span K
  heat : Span K
  work : Span K

def Span.radius (e : Span K) := (e.hi-e.lo)/2
def Span.center (e : Span K) := (e.hi+e.lo)/2

structure Exact (D : Set α) (u : α → ℝ) (e : Span ℝ) : Prop where
  low : ∃ p∈D, u p=e.lo
  high : ∃ p∈D, u p=e.hi
  encloses : ∀ p∈D, u p∈Icc e.lo e.hi

def Covers (D : Set α) (u : α → ℝ) (x r : ℝ) := ∀ p∈D, |u p-x|≤r

variable {e : Span ℝ} {C : Limits ℝ}

theorem feasible (he : Exact D u e) : e.lo≤e.hi := by
  obtain ⟨p,hp,_⟩ := he.low
  exact (he.encloses p hp).1.trans (he.encloses p hp).2

theorem coverage (he : Exact D u e) :
    Covers D u x r ↔ e.hi-r≤x ∧ x≤e.lo+r := by
  constructor
  · intro h
    obtain ⟨p,hp,ep⟩ := he.low
    obtain ⟨v,hv,ev⟩ := he.high
    exact ⟨by linarith only [ev,(abs_le.mp (h v hv)).2],by linarith only [ep,(abs_le.mp (h p hp)).1]⟩
  rintro ⟨h₁,h₂⟩ p hp
  rw [abs_le]
  have hv := he.encloses p hp
  exact ⟨by linarith only [h₂,hv.1],by linarith only [h₁,hv.2]⟩

theorem span_optimum (he : Exact D u e) : (∃ x, Covers D u x r) ↔ e.radius≤r := by
  simp only [coverage he,Span.radius]
  exact ⟨fun ⟨_,h₁,h₂⟩ => by linarith only [h₁,h₂],
    fun h => ⟨e.center,by unfold Span.center;constructor <;> linarith only [h]⟩⟩

structure Profile (D : Set α) (u f : α → ℝ) (q : ℝ) (C : Limits ℝ) : Prop where
  pos : 0<q
  le : q≤1
  load : Exact D u C.load
  heat : Exact D f C.heat
  work : Exact D (fun p => q*u p-f p) C.work

def Common (D : Set α) (u f : α → ℝ) (q x y z r : ℝ) :=
  Covers D u x r ∧ Covers D f y r ∧ Covers D (fun p => q*u p-f p) z r

def free (C : Limits K) := max C.load.radius (max C.heat.radius C.work.radius)
def coherent (q : K) (C : Limits K) :=
  max (free C) (max ((C.heat.hi+C.work.hi-q*C.load.lo)/(2+q))
    ((q*C.load.hi-C.heat.lo-C.work.lo)/(2+q)))

theorem unconstrained (P : Profile D u f q C) :
    (∃ x y z, Common D u f q x y z r) ↔ free C≤r := by
  rw [free,max_le_iff,max_le_iff,←span_optimum P.load,←span_optimum P.heat,←span_optimum P.work]
  exact ⟨fun ⟨x,y,z,hs,ht,hw⟩ => ⟨⟨x,hs⟩,⟨y,ht⟩,⟨z,hw⟩⟩,
    fun ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ => ⟨x,y,z,hx,hy,hz⟩⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.feasible
#print axioms Kasumi.PressureBox.coverage
#print axioms Kasumi.PressureBox.span_optimum
#print axioms Kasumi.PressureBox.unconstrained
