import BalancedForce
import Mathlib.Algebra.BigOperators.Option

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

def mask (b : Bool) (j : Bool × Fin N) : ℝ := if j.1=b then 1 else 0
def combined (f g : ℝ → ℝ) (r : Coords N) :=
  weighted (mask true) f r + weighted (mask false) g r
def energy (S T : Train a) (f g : ℝ → ℝ) := testSum S.points f+testSum T.points g
def rowSum (r : Coords N) := weighted (mask true) id r
def anchor : Option (Fin N) → Coords N → ℝ
  | none => rowSum
  | some k => constraint signs k

theorem masked (b : Bool) (r : Coords N) (f : ℝ → ℝ) :
    weighted (mask b) f r=testSum (row r b) f := by
  rw [weighted,Fintype.sum_prod_type,Fintype.sum_bool]
  cases b <;> simp [mask,row,testSum,List.map_ofFn,List.sum_ofFn]

theorem measured (hs : row r true=S.points) (ht : row r false=T.points) (f g : ℝ → ℝ) :
    combined f g r=energy S T f g := by
  rw [combined,masked,masked,hs,ht,energy]

theorem summed (hs : row r true=S.points) : rowSum r=powers S.points 1 := by
  simp [rowSum,masked,hs,powers,id]
  rfl

theorem w_cont (w : Bool × Fin N → ℝ) (hf : Continuous f) :
    Continuous (weighted w f) :=
  continuous_finset_sum _ (fun j _ => continuous_const.mul (hf.comp (continuous_apply j)))

theorem both_cont (hf : Continuous f) (hg : Continuous g) :
    Continuous (combined (N:=N) f g) := (w_cont _ hf).add (w_cont _ hg)

def directional (a : Range) (r : Coords N) (f g : ℝ → ℝ) :=
  Stationary.differential a (mask true) r f + Stationary.differential a (mask false) r g
def gradient (a : Range) (r : Coords N) : Option (Fin N) → Coords N →L[ℝ] ℝ
  | none => Stationary.differential a (mask true) r (fun _ => 1)
  | some k => Stationary.differential a signs r (derivativePower k)

theorem d_anchor (a : Range) (r : Coords N) (i : Option (Fin N)) :
    HasStrictFDerivAt (anchor i ∘ keep a r) (gradient a r i) r := by
  cases i with
  | none => exact strict_sum a (mask true) r id (fun _ => 1) (fun _ => hasStrictDerivAt_id _)
  | some k => exact constraint_strict a signs r k

def Regular (F f : ℝ → ℝ) := ∀ p : ℝ, HasStrictDerivAt F (f p) p

theorem regular_cont (h : Regular F f) : Continuous F :=
  continuous_iff_continuousAt.mpr fun p => (h p).continuousAt

theorem d_combined (a : Range) (r : Coords N) (hf : Regular F f) (hg : Regular G g) :
    HasStrictFDerivAt (combined F G ∘ keep a r) (directional a r f g) r :=
  (strict_sum a (mask true) r F f (fun _ => hf _)).add (strict_sum a (mask false) r G g (fun _ => hg _))

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.masked
#print axioms Kasumi.Buried.Moment.Balanced.measured
#print axioms Kasumi.Buried.Moment.Balanced.summed
#print axioms Kasumi.Buried.Moment.Balanced.w_cont
#print axioms Kasumi.Buried.Moment.Balanced.both_cont
#print axioms Kasumi.Buried.Moment.Balanced.d_anchor
#print axioms Kasumi.Buried.Moment.Balanced.regular_cont
#print axioms Kasumi.Buried.Moment.Balanced.d_combined
