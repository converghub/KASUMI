import BalancedMinimum

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

open intervalIntegral
def segment (g : ℝ → ℝ) (q p t : ℝ) := g (affine q t p)
def aggregate (g : ℝ → ℝ) (q : ℝ) (xs : List ℝ) (t : ℝ) :=
  testSum xs (fun p => segment g q p t)

theorem segment_cont (hg : Continuous g) (q p : ℝ) : Continuous (segment g q p) := by
  unfold segment affine;fun_prop

theorem integral_secant (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hx : x≠q) :
    (∫ t in (0:ℝ)..1, segment g q x t)=(f x-f q)/(x-q) := by
  rw [eq_div_iff (sub_ne_zero.mpr hx),←integral_mul_const]
  have he (t : ℝ) : HasDerivAt (fun s => f (affine q s x)) (segment g q x t*(x-q)) t := by
    have h := (hf (affine q t x)).comp t (((hasDerivAt_id' t).mul_const (x-q)).const_add q)
    simpa only [one_mul,segment,affine,Function.comp_def] using h
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => he t)
    (((segment_cont hg q x).mul continuous_const).intervalIntegrable _ _)]
  simp [affine]

theorem aggregate_cont (hg : Continuous g) (q : ℝ) (xs : List ℝ) :
    Continuous (aggregate g q xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons p xs ih => exact (segment_cont hg q p).add ih

theorem integral_many (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (xs : List ℝ) (hx : ∀ p∈xs, p≠q) :
    (∫ t in (0:ℝ)..1, aggregate g q xs t) =
      testSum xs (fun p => (f p-f q)/(p-q)) := by
  induction xs with
  | nil => simp [aggregate,testSum]
  | cons x xs ih =>
    have he : aggregate g q (x::xs) = fun t => segment g q x t+aggregate g q xs t := rfl
    rw [he,integral_add ((segment_cont hg q x).intervalIntegrable _ _)
      ((aggregate_cont hg q xs).intervalIntegrable _ _),integral_secant hf hg (hx x List.mem_cons_self),
      ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))]
    rfl

theorem integrate_force (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hs : Free S q) :
    (∫ t in (0:ℝ)..1, aggregate g q S.points t) = force S q f := by
  rw [integral_many hf hg _ hs.avoid]
  exact centered hs f (f q)

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.segment_cont
#print axioms Kasumi.Buried.Moment.Balanced.integral_secant
#print axioms Kasumi.Buried.Moment.Balanced.aggregate_cont
#print axioms Kasumi.Buried.Moment.Balanced.integral_many
#print axioms Kasumi.Buried.Moment.Balanced.integrate_force
