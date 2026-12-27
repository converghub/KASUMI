import InteriorRankMinimax

/-! A common pressure pole gives an exact reciprocal difference from one row and a scalar translation. No isolation of any root to a prescribed decimal accuracy is required. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

open Buried.Moment.Higher Buried.Moment.Higher.Optic BuriedFV
variable {A : Buried.Range} {J : List ℝ} {T : Train A}
variable (D : ℝ) (b₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def reciprocal {K : Type} [_root_.Field K] (c : K) (f : Fin n → K) := ∑ i, 1/(c+f i)

def node {K : Type} [_root_.Field K] (f : Fin n → K) (t : K) := ∏ i, (t-f i)

def translateGap {K : Type} [_root_.Field K] (c a : K) (f : Fin n → K) :=
  -(a*reciprocal c f)/(node f (-c)-a)

theorem node_eval (f : Fin n → ℝ) (x : ℝ) : node f x=(monicRow f).eval x :=
  (monic_eval f x).symm

theorem pole_nonzero (hc : 0<c) (hf : Boxed f) : node f (-c)≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact ne_of_lt (by linarith only [hc,(hf i).1])

theorem list_log (hc : 0<c) (hU : ∀ u∈U, 0≤u) :
    (prodP (U.map loc)).derivative.eval (-c)=
      -((prodP (U.map loc)).eval (-c) * testSum U (fun x => 1/(c+x))) := by
  induction U with
  | nil => simp [prodP,testSum]
  | cons u U ih =>
    obtain ⟨hu,hU⟩ := List.forall_mem_cons.mp hU
    have hp : 0<c+u := add_pos_of_pos_of_nonneg hc hu
    rw [List.map_cons,prodP,mirror_twice,derivative_mul,derivative_X_sub_C,one_mul,
      eval_add,eval_mul,eval_mul,eval_sub,eval_X,eval_C,ih hU]
    simp only [testSum,List.map_cons,List.sum_cons]
    field_simp
    ring

theorem row_log (hc : 0<c) (hf : Boxed f) :
    (monicRow f).derivative.eval (-c)= -(node f (-c)*reciprocal c f) := by
  have h := list_log (U:=List.ofFn f) hc
    (List.forall_mem_ofFn_iff.mpr (fun i => (hf i).1))
  rw [testSum,List.map_ofFn f (fun x => 1/(c+x)),List.sum_ofFn] at h
  rw [node_eval]
  exact h

theorem translate_exact (hc : 0<c) (hf : Boxed f) (hg : Boxed g)
    (he : monicRow f-monicRow g=C a) :
    reciprocal c f-reciprocal c g=translateGap c a f := by
  have hx := congrArg (fun P : ℝ[X] => P.eval (-c)) he
  simp only [eval_sub,eval_C,←node_eval] at hx
  have hy := congrArg (fun P : ℝ[X] => P.derivative.eval (-c)) he
  simp only [map_sub,eval_sub,derivative_C,eval_zero,row_log hc hf,row_log hc hg] at hy
  have hq : node f (-c)-a=node g (-c) := by linarith only [hx]
  rw [translateGap,hq,eq_div_iff (pole_nonzero hc hg)]
  linear_combination -hy - reciprocal c f*hx

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.node_eval
#print axioms Kasumi.InteriorRank.pole_nonzero
#print axioms Kasumi.InteriorRank.list_log
#print axioms Kasumi.InteriorRank.row_log
#print axioms Kasumi.InteriorRank.translate_exact
