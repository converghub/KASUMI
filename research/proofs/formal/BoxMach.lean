import BoxUniversal
import BuriedWeakMach

/-! The threshold concerns the incoming normal Mach number relative to the shock. It is independent of the observer's laboratory Mach number. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

variable {l v : ℝ}


variable (H : Range P a b) (hi : inside l v P) (hl : 1<l) (hv : l≤v)

def mach (p : ℝ) := Real.sqrt ((3*p+1)/4)
def transition := Real.sqrt (3*Real.sqrt 2-2)
def lossFree (l v : ℝ) := ∀ P a b, Range P a b → inside l v P →
  worst P a b=free (envelope P a b)

theorem relative (z : BuriedWeak.Setup) {a : Buried.Range} (T : Buried.Train a)
    (k : BuriedWeak.Index T) (r t : ℝ) (u : BuriedWeak.Cross) (hr : r^2=1) (i : SlipShock.I) :
    BuriedWeak.normalMach (SlipLink.g z.L z.hL i) (BuriedWeak.normalIn z.D r (T.points.get k))
      (BuriedWeak.incoming z T k r t u i) = mach (T.points.get k) :=
  BuriedWeak.relative_Mach z T k r t u hr i

theorem monotone (hx : 1<x) : mach x<mach y ↔ x<y := by
  rw [mach,mach,Real.sqrt_lt_sqrt_iff (by linarith only [hx])]
  constructor <;> intro h <;> linarith only [h]

theorem at_boundary : transition=mach critical := by
  rw [transition,mach,critical];congr 1;ring

theorem mach_switch (hl : 1<l) (hv : l<v) :
    1<Ratio l v ↔ mach l<transition ∧ transition<mach v := by
  rw [at_boundary,monotone hl,monotone crossing.1,critical_eq hl hv.le]

theorem exact_regime (hl : 1<l) (hv : l<v) :
    lossFree l v ↔ mach v≤transition ∨ transition≤mach l := by
  have he : lossFree l v ↔ ValidRatio l v 1 := by
    constructor
    · intro h P a b hp hP
      rw [one_mul,h P a b hp hP]
    intro h P a b hp hP
    have hh := h _ _ _ hp hP
    rw [one_mul] at hh
    exact hh.antisymm (price_one hp).1
  rw [he,smallest hl hv,←not_lt,mach_switch hl hv,not_and_or,not_lt,not_lt,or_comm]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.relative
#print axioms Kasumi.PressureBox.monotone
#print axioms Kasumi.PressureBox.at_boundary
#print axioms Kasumi.PressureBox.mach_switch
#print axioms Kasumi.PressureBox.exact_regime
