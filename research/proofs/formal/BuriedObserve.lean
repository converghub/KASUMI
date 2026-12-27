import BuriedTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! All observables are sums of actual integrals over the physical subintervals. The two halves share a translating laboratory origin. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
open intervalIntegral
open MovingPatch
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D : ℝ) (b : ℝ → ℝ) (y α r : ℝ) (hr : r^2=1)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
variable (i : I)

abbrev Gauge := (I → State V) → ℝ

def sectionOf (D : ℝ) (b : ℝ → ℝ) (y t r : ℝ) (ψ : Gauge)
    (w : Field) (l u : ℝ) := ∫ z in l..u, ψ (value D b y w t (r*z))

def innerHalf (t : ℝ) (ψ : Gauge) :=
  sectionOf D b y t r ψ (middle h α) 0 (core a p t) +
  sectionOf D b y t r ψ (inlet h α r) (core a p t) (meet a p t) +
  sectionOf D b y t r ψ (buffer a α r) (meet a p t) (outer t)

def edgeHalf (t : ℝ) (ψ : Gauge) := sectionOf D b y t r ψ (ambient r) (outer t) 2

def cell (t : ℝ) (ψ : Gauge) :=
  innerHalf h D b y α 1 t ψ + innerHalf h D b y α (-1) t ψ +
  (edgeHalf D b y 1 t ψ + edgeHalf D b y (-1) t ψ)

def sensor (i : I) (F G P : ℝ → ℝ) : Gauge :=
  fun q => F ((q i).v 1)*(q i).ρ + (G ((q i).v 0)*(q i).ρ+P (q i).p)

def transversal (F : ℝ → ℝ) (α r c m : ℝ) := F (c+α*r*m)
def transverseMass (F : ℝ → ℝ) (α r c l u : ℝ) :=
  ∫ m in l..u, transversal F α r c m

theorem left_chart (ψ : Gauge) (w : Field) (l u t : ℝ) :
    sectionOf D b y t (-1) ψ w l u = ∫ z in -u..-l, ψ (value D b y w t z) := by
  simp only [sectionOf,neg_one_mul]
  exact integral_comp_neg (fun z => ψ (value D b y w t z))

theorem along_mass (F G P : ℝ → ℝ) (hf : Continuous F)
    (w : Field) (t l u U c : ℝ) (μ : ℝ → ℝ)
    (hm : ∀ z, HasDerivAt μ (w.ρ t) z)
    (hu : ∀ z, w.u t (r*z) = U) (hv : ∀ z, w.v t (r*z)=α*r*μ z) (ha : w.a t = 0)
    (hc : b y = c) :
    sectionOf D b y t r (sensor i F G P) w l u =
      j i*transverseMass F α r c (μ l) (μ u) +
      (u-l)*(G (D+U)*(j i*w.ρ t)+P (j i*w.p)) := by
  have hf' : Continuous (transversal F α r c) :=
    hf.comp (continuous_const.add (continuous_const.mul continuous_id'))
  have H : (fun z => sensor i F G P (value D b y w t (r*z))) =
      fun z => j i * ((transversal F α r c ∘ μ) z * w.ρ t) +
        (G (D+U)*(j i*w.ρ t)+P (j i*w.p)) := by
    funext z
    simp only [sensor,value,state,Matrix.cons_val_one,Matrix.cons_val_zero,hu,hv,ha,hc,
      mul_zero,add_zero,transversal,Function.comp_apply]
    ring
  have cs : Continuous μ := continuous_iff_continuousAt.mpr fun z => (hm z).continuousAt
  have hi := (continuous_const.mul ((hf'.comp cs).mul continuous_const) :
    Continuous (fun z => j i * ((transversal F α r c ∘ μ) z * w.ρ t))).intervalIntegrable (μ:=MeasureTheory.volume) l u
  unfold sectionOf
  rw [H,integral_add hi intervalIntegrable_const,integral_const,smul_eq_mul,integral_const_mul]
  rw [integral_comp_mul_deriv (f:=μ) (f':=fun _ => w.ρ t) (fun z _ => hm z)
    continuousOn_const hf']
  rfl

end Kasumi.Buried
#print axioms Kasumi.Buried.left_chart
#print axioms Kasumi.Buried.along_mass
