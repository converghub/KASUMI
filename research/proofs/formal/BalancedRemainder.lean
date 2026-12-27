import BalancedConvexOrder

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

open intervalIntegral

theorem poly_plus (hn : 2≤N) (hp : Pair N S T) (D : Jet) :
    polySum S D (N+1)-polySum T D (N+1)=
      (D N a.hi+D (N+1) a.hi*((N:ℝ)+1)*(a.hi-mean S))*orientation S T N := by
  have he := final_poly hp D (by omega)
  have hv := trunc_first hn hp (x:=a.hi) le_rfl
  rw [truncated,at_upper _ le_rfl,at_upper _ le_rfl] at hv
  rw [poly_succ,poly_succ]
  linear_combination he+D (N+1) a.hi*hv

theorem expansion (h : Smooth a (N+3) D) (hn : 2≤N) (hp : Pair N S T) :
    diff D S T=(D N a.hi+D (N+1) a.hi*((N:ℝ)+1)*(a.hi-mean S))*orientation S T N+
      ((N:ℝ)+2)*(∫ s in a.lo..a.hi, D (N+2) s*truncated S T (N+1) s) := by
  have he := poly_plus hn hp D
  unfold polySum at he
  rw [subtract_formula (k:=N+1) h (by omega),he,Nat.cast_succ]
  ring

def excess (A B S T : Train a) (N : ℕ) :=
  ∫ t in a.lo..a.hi, truncated S T (N+1) t-truncated A B (N+1) t

theorem compare_curvature (h : Smooth a (N+3) D) (hn : 2≤N) (hp : Pair N S T) (hq : Pair N A B)
    (hd : orientation S T N=orientation A B N) (hm : mean S=mean A)
    (ho : ∀ s, truncated A B (N+1) s ≤ truncated S T (N+1) s) :
    ∃ z, Admits a z ∧ diff D S T-diff D A B=
      ((N:ℝ)+2)*excess A B S T N*D (N+2) z := by
  have hc := h.cont (N+2) (by omega)
  have hg := (rho_cont S T (N+1)).sub (rho_cont A B (N+1))
  obtain ⟨z,hz,ht⟩ := average (a:=a) hc hg (fun s => sub_nonneg.mpr (ho s))
  have hh (X Y : Train a) := (hc.mul (rho_cont X Y (N+1)).continuousOn).intervalIntegrable_of_Icc
    (μ:=MeasureTheory.volume) a.valid
  simp only [Pi.sub_apply,mul_sub] at ht
  rw [integral_sub (hh S T) (hh A B)] at ht
  refine ⟨z,hz,?_⟩
  rw [expansion h hn hp,expansion h hn hq,hd,hm,excess]
  linear_combination ((N:ℝ)+2)*ht

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.poly_plus
#print axioms Kasumi.Buried.Moment.Balanced.expansion
#print axioms Kasumi.Buried.Moment.Balanced.compare_curvature
