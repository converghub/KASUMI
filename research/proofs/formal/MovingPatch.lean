import EulerRay
import Mathlib.Algebra.BigOperators.Option

/-! A slice through a moving graph. In graph coordinates ξ=x₁-S(t,y),
the spatial flux on ξ=constant is scaled by the surface Jacobian.
Tangential divergence is retained on the slice. -/
noncomputable section
namespace Kasumi.MovingPatch
open EulerRay FrontHeat Finset
open NormalTrace (State)
open StiffPhase (EOS)

variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
abbrev Slots (B : Type*) := Option (Option B)

structure Frame (A B : Type*) where
  ν : ℝ → A → ℝ
  D : ℝ → ℝ
  scale : ℝ → ℝ
  tangent : B → Axis A

def normal (f : Frame A B) (t : ℝ) : Axis A :=
  ⟨fun a => f.scale t * f.ν t a, f.scale t * f.D t⟩

def slot (f : Frame A B) (t : ℝ) : Slots B → Axis A
  | none => time A
  | some none => normal f t
  | some (some b) => f.tangent b

structure Patch (I A B : Type*) where
  q : ℝ → ℝ → I → State A
  k : ℝ → ℝ → I → I → ℝ
  h : ℝ → ℝ → I → I → ℝ
  r : ℝ → ℝ → Slots B → I → Rates A
  lateral : ℝ → ℝ → B → ℝ → I → State A

structure Solves (g : I → EOS) (f : Frame A B) (w : Patch I A B) (t x : ℝ) : Prop where
  pde : At g (slot f t) (w.q t x) (w.k t x) (w.h t x) (w.r t x)
  dt : ∀ i, Along (g i) (time A) (fun s => w.q s x i) t (w.r t x none i)
  dx : ∀ i, Along (g i) (normal f t) (fun y => w.q t y i) x (w.r t x (some none) i)
  side : ∀ b, w.lateral t x b 0 = w.q t x
  dy : ∀ b i, Along (g i) (f.tangent b) (fun y => w.lateral t x b y i) 0
    (w.r t x (some (some b)) i)

variable (g : I → EOS) (f : Frame A B) (w : Patch I A B)

def store (t x : ℝ) := totalU g (w.q t x)
def current (t x : ℝ) := densityFlux g (normal f t) (w.q t x)
def differential (b : Slots B) (t x : ℝ) :=
  ∑ i, value (g i) (slot f t b) (w.q t x i) (w.r t x b i)
def sideFlow (t x : ℝ) := ∑ b, differential g f w (some (some b)) t x
def work (t x : ℝ) := compression g (slot f t) (w.q t x) (w.r t x)
def drag (t x : ℝ) := friction (w.q t x) (w.k t x)

variable {g f w} {t x : ℝ}

theorem storage (s : Solves g f w t x) :
    HasDerivAt (fun y => store g w y x) (differential g f w none t x) t := by
  have h := HasDerivAt.sum (u:=univ) fun i _ => differentiate (s.dt i)
  have e : (fun y => store g w y x) = fun y => densityFlux g (time A) (w.q y x) :=
    funext fun y => (temporal _ _).symm
  rw [e]
  exact h

theorem normal_flux (s : Solves g f w t x) :
    HasDerivAt (current g f w t) (differential g f w (some none) t x) x :=
  HasDerivAt.sum (u:=univ) fun i _ => differentiate (s.dx i)

theorem transverse (s : Solves g f w t x) (b : B) :
    HasDerivAt (fun y => densityFlux g (f.tangent b) (w.lateral t x b y))
      (differential g f w (some (some b)) t x) 0 := by
  have h := HasDerivAt.sum (u:=univ) fun i _ => differentiate (s.dy b i)
  simp only [s.side] at h
  exact h

theorem smooth (s : Solves g f w t x) :
    differential g f w none t x + differential g f w (some none) t x =
      work g f w t x + drag w t x - sideFlow g f w t x := by
  have e := mixture s.pde
  rw [Fintype.sum_option,Fintype.sum_option] at e
  change differential g f w none t x + (differential g f w (some none) t x +
    sideFlow g f w t x) = work g f w t x + drag w t x at e
  linarith only [e]

omit [Fintype B] in
theorem scaled (f : Frame A B) (t : ℝ) (e : EOS) (a : State A) :
    inside e (normal f t) a = f.scale t * flux e (f.ν t) (f.D t) a := by
  simp only [inside,normal,flux,NormalTrace.u,mul_assoc,←mul_sum]
  ring

structure Interface (g : I → EOS) (f : Frame A B) (l r : Patch I A B) (t x : ℝ) : Prop where
  positive : 0 < f.scale t
  traces : ∀ i, Oriented (g i) (f.ν t) (f.D t) (l.q t x i) (r.q t x i)

variable (g f) (l r : Patch I A B)
def reversible (x t : ℝ) := f.scale t * ∑ i,
  revBoth (g i) (f.ν t) (f.D t) (l.q t x i) (r.q t x i)
def heating (x t : ℝ) := f.scale t * ∑ i,
  shockBoth (g i) (f.ν t) (f.D t) (l.q t x i) (r.q t x i)

variable {g f l r}

omit [Fintype B] in
theorem jump (s : Interface g f l r t x) :
    current g f r t x - current g f l t x =
      reversible g f l r x t + heating g f l r x t ∧ 0 ≤ heating g f l r x t := by
  refine ⟨?_,mul_nonneg s.positive.le (sum_nonneg fun i _ => (splitBoth (s.traces i)).2)⟩
  simp only [current,densityFlux,reversible,heating,scaled,←mul_sum,←mul_sub,←mul_add,
    ←sum_sub_distrib,←sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun i _ => (splitBoth (s.traces i)).1)
end Kasumi.MovingPatch
#print axioms Kasumi.MovingPatch.storage
#print axioms Kasumi.MovingPatch.normal_flux
#print axioms Kasumi.MovingPatch.transverse
#print axioms Kasumi.MovingPatch.smooth
#print axioms Kasumi.MovingPatch.scaled
#print axioms Kasumi.MovingPatch.jump
