import MomentCancel
import MomentTally
import MomentTransport

/-! Integral representation for the matched spectra, with a second identity that keeps track of the endpoint contribution. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

open intervalIntegral

variable (hn : 2≤N) (hp : Pair N S T)
include hn hp

theorem peano (h : Smooth a (N+1) D) :
    diff D S T=N*(∫ s in a.lo..a.hi, D N s*truncated S T (N-1) s) := by
  have h' : Smooth a (N-1+2) D := by rw [show N-1+2=N+1 by omega]; exact h
  have he := subtract_formula h' (by omega) S T
  have hc := cancel_poly hp D (show N-1<N by omega)
  unfold polySum at hc
  rw [hc,sub_self,zero_add,show N-1+1=N by omega,Nat.cast_sub (by omega),Nat.cast_one,
    sub_add_cancel] at he
  exact he

theorem normalized (h : Smooth a (N+1) D) (hg : inverse T < inverse S) :
    diff D S T=orientation S T N * (∫ s in a.lo..a.hi, D N s*density S T N s) := by
  have hnz : 0<orientation S T N := (signed_equiv hn hp).1.mpr hg
  rw [peano hn hp h,←integral_const_mul,←integral_const_mul]
  apply integral_congr
  intro s _
  unfold density
  field_simp
  ring

theorem endpoint (h : Smooth a (N+2) D) :
    diff D S T=D N a.hi*orientation S T N+
      ((N:ℝ)+1)*(∫ s in a.lo..a.hi, D (N+1) s*truncated S T N s) := by
  have he := final_poly hp D (by omega)
  unfold polySum at he
  rw [subtract_formula h (by omega),he]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.peano
#print axioms Kasumi.Buried.Moment.normalized
#print axioms Kasumi.Buried.Moment.endpoint
