import BuriedWeakSupport

/-! The only bulk source region has spatially disjoint support from this test, even on the chosen tile. This fact is checked on the actual piecewise field. -/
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

def NoSlipWork (w : Buried.Field) (t x : ℝ) := w.a t=0 ∧ w.ux t x=0

theorem quiet_source (hs : NoSlipWork w t x) (z : ℝ) (i : I) (m : Kind) :
    source (g P.L P.hL) (value P.D P.b z w t x) (w.ux t x) i m = 0 := by
  cases m with
  | momentum k =>
    fin_cases k <;> simp [source,value,resistance,hs.1]
  | _ => simp [source,value,resistance,conduction,heat_share,hs.1,hs.2,
      PhaseAffine.dot,Fin.sum_univ_three]

theorem quiet_support (h : Admits a p) (ht : t ∈ times a) (x : ℝ) (hx : x < 1/2) (d : ℝ) :
    NoSlipWork (active P h r t x) t d := by
  have h₁ : x ≤ outer t := by
    unfold outer
    linarith only [hx,ht.2,window_lt a]
  rw [active,if_pos h₁]
  split_ifs <;> exact ⟨rfl,rfl⟩

theorem quiet_cell (h : Admits a p) (ht : t ∈ times a) (c X : ℝ)
    (hx : c+P.D*t-1/2 < X ∧ X < c+P.D*t+1/2) :
    NoSlipWork (cellAt P h c t X).field t (cellAt P h c t X).localX := by
  unfold cellAt
  split
  · exact quiet_support P (-1) h ht (-1*(X-(c+P.D*t))) (by linarith) _
  exact quiet_support P 1 h ht (1*(X-(c+P.D*t))) (by linarith) _

theorem quiet_test {X : ℝ} {u : Cross} (hr : r^2=1) (ht : t ∈ times a)
    (hn : (pulseTest P T ξ k B r t₀ t₁).val ((t,X),u) ≠ 0) :
    NoSlipWork (sample P T ξ t X).field t (sample P T ξ t X).localX := by
  have hs := close_support B r t₀ t₁ hr u hn
  have hX : X ∈ Ioc (site ξ k.val+P.D*t-2) (site ξ k.val+P.D*t+2) := by
    constructor <;> linarith
  rw [sampleAt P T ξ k t X hX]
  exact quiet_cell P (ok T k) ht _ _ hs

variable {t₀ t₁} (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include hr ht hj

theorem no_bulk (i : I) (m : Kind) :
    fromBulk P T ξ i m (pulseTest P T ξ k B r t₀ t₁) B t₀ t₁ = 0 := by
  rw [bulk_source]
  apply integral_zero_on ht
  intro t h
  apply integral_zero_on (width_nonnegative P T ξ t)
  intro X _
  apply across_zero_on
  intro u _
  by_cases he : (pulseTest P T ξ k B r t₀ t₁).val ((t,X),u) = 0
  · rw [he,mul_zero]
  exact mul_eq_zero_of_left
    (quiet_source P (quiet_test P T ξ k B r t₀ t₁ hr (hj h) he) u.2 i m) _

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.quiet_source
#print axioms Kasumi.BuriedWeak.quiet_support
#print axioms Kasumi.BuriedWeak.quiet_cell
#print axioms Kasumi.BuriedWeak.quiet_test
#print axioms Kasumi.BuriedWeak.no_bulk
