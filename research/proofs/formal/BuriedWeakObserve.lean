import BuriedWeakSelector

/-! The instrument takes laboratory currents as data. It requires the number of tiles, their origin, translation, and pressure range. It does not take the pressure list, sheet locations, or a reference solution. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (k : Index T) (B : Rect) (r : ℝ) (t₀ t₁ : ℝ)

abbrev Currents := Axis V → Event → ℝ

def observeCurrents (a : Range) (D ξ : ℝ) (n j : ℕ) (B : Rect) (r t₀ t₁ : ℝ)
    (J : Currents) :=
  let φ := oneFace D (site ξ j) r B t₀ t₁ a
  (-∫ t in t₀..t₁, ∫ X in ξ+D*t..ξ+4*n+D*t, BuriedWeak.across B (fun u =>
    let e : Event := ((t,X),u)
    J (EulerRay.time V) e * partialAt φ τ e + J (ray 0) e * partialAt φ ex e +
    J yAxis e * partialAt φ ey e + J zAxis e * partialAt φ ez e))

def currents (i : I) (m : Kind) : Currents :=
  fun n e => stream n (g P.L P.hL i) (stateAt P T ξ e.1.1 e.1.2 e.2.2 i) m

def signal (i : I) (m : Kind) (j : ℕ) :=
  observeCurrents a P.D ξ T.points.length j B r t₀ t₁ (currents P T ξ i m)

def output (L : I → ℝ) (i : I) (p : ℝ) := j i*(p+1)/2-L i

theorem output_eq (L : I → ℝ) (i : I) (p : ℝ) :
    atom L i p .internal = output L i p := by
  rw [atom,reversible,sub_add_cancel]
  rfl

variable (hc : Continuous P.b)
include hc
theorem signal_formula (i : I) (m : Kind) :
    signal P T ξ B r t₀ t₁ i m k.val =
      -transported4 P T ξ i m (pulseTest P T ξ k B r t₀ t₁) B t₀ t₁ := by
  rw [transport_formula T ξ i m _ B hc]
  rfl

variable {t₀ t₁} (hr : r^2=1) (ht : t₀ < t₁) (hj : Icc t₀ t₁ ⊆ times a) (hb : OpenRect B)
include hr ht hj

include hb

theorem exact_signal (i : I) (m : Kind) :
    signal P T ξ B r t₀ t₁ i m k.val = atom P.L i (T.points.get k) m := by
  have h := interior_balance i m ht.le (test_trace P T ξ k B r t₀ t₁ hr) hc hj
  rw [separate_sources T ξ i m _ B hc ht.le hj,no_bulk P T ξ k B r hr ht.le hj,add_zero,
    pulses,select_sheet P T ξ k B r hr ht hj hb] at h
  rw [signal_formula P T ξ k B r t₀ t₁ hc]
  exact neg_eq_of_add_eq_zero_right h

theorem internal_signal (i : I) :
    signal P T ξ B r t₀ t₁ i .internal k.val = output P.L i (T.points.get k) :=
  (exact_signal P T ξ k B r hc hr ht hj hb i .internal).trans (output_eq ..)

theorem entropy_signal (i : I) :
    signal P T ξ B r t₀ t₁ i .entropy k.val = generated i (T.points.get k) :=
  exact_signal P T ξ k B r hc hr ht hj hb i .entropy

theorem null_signal (i : I) (m : Kind) (hm : conservative m) :
    signal P T ξ B r t₀ t₁ i m k.val = 0 := by
  rw [exact_signal P T ξ k B r hc hr ht hj hb,no_atom hm]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.output_eq
#print axioms Kasumi.BuriedWeak.signal_formula
#print axioms Kasumi.BuriedWeak.exact_signal
#print axioms Kasumi.BuriedWeak.internal_signal
#print axioms Kasumi.BuriedWeak.entropy_signal
#print axioms Kasumi.BuriedWeak.null_signal
