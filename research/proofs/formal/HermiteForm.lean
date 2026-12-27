import HermiteRecursion

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
variable {N : ℕ} {v : ℕ → ℝ} {xs : List ℂ}

def atPoint (N : ℕ) (u : ℕ → ℂ) (z : ℂ) := ∑ i ∈ range N, u i*z^i

def form (N : ℕ) (u : ℕ → ℂ) (s : ℕ → ℂ) :=
  (∑ i ∈ range N, ∑ j ∈ range N, u i*conj (u j)*s (i+j)).re

def weight (x y : ℝ) (z : ℂ) : ℂ := x+y*z

def term (N : ℕ) (u : ℕ → ℂ) (x y : ℝ) (z : ℂ) :=
  (atPoint N u z*conj (atPoint N u (conj z))*weight x y z).re

def energy (N : ℕ) (v : ℕ → ℝ) (x y : ℝ) (u : ℕ → ℂ) :=
  form N u fun i => ((x*moments N v i+y*moments N v (i+1) : ℝ) : ℂ)

def Positive (N : ℕ) (v : ℕ → ℝ) (x y : ℝ) :=
  ∀ u, 0 ≤ energy N v x y u

variable (N : ℕ) (u : ℕ → ℂ) (x y : ℝ)

theorem at_nodes {ys : List ℂ} (hn : 0 < N) (hy : ys.length=N) (f : ℂ → ℂ) :
    ∃ w, ∀ z ∈ ys, atPoint N w z = f z := by
  classical
  let F := Lagrange.interpolate ys.toFinset id f
  have hi : Set.InjOn id (ys.toFinset : Set ℂ) := Set.injOn_id _
  have hd := Lagrange.degree_interpolate_lt f hi
  have hl : F.natDegree < N := by
    by_cases hz : F = 0
    · rwa [hz,Polynomial.natDegree_zero]
    exact lt_of_lt_of_le ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr hd)
      (ys.toFinset_card_le.trans_eq hy)
  refine ⟨F.coeff,fun z hz => ?_⟩
  rw [atPoint,←Polynomial.eval_eq_sum_range' hl]
  exact Lagrange.eval_interpolate_at_node f hi (List.mem_toFinset.mpr hz)

theorem form_add (s t : ℕ → ℂ) :
    form N u (fun j => s j+t j) = form N u s+form N u t := by
  simp only [form,mul_add,sum_add_distrib,Complex.add_re]

theorem simple (z : ℂ) : form N u (fun j => z^j*weight x y z) = term N u x y z := by
  unfold form term atPoint
  rw [map_sum,sum_mul,sum_mul]
  apply congrArg Complex.re
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul,map_pow,starRingEnd_self_apply,pow_add]
  ring

theorem evaluated (ys : List ℂ) :
    form N u (fun j => x*tracePower ys j+y*tracePower ys (j+1)) =
      (ys.map (term N u x y)).sum := by
  induction ys with
  | nil => simp [tracePower,form]
  | cons z ys ih =>
    rw [List.map_cons,List.sum_cons,←simple,←ih,←form_add]
    congr 1
    funext j
    simp only [weight,tracePower,List.map_cons,List.sum_cons,pow_succ]
    ring

theorem energy_roots (hx : xs.length=N) (he : ∀ j, coef xs j = (v j : ℂ)) :
    energy N v x y u = (xs.map (term N u x y)).sum := by
  rw [energy,←evaluated]
  simp only [trace_exact hx he,Complex.ofReal_add,Complex.ofReal_mul]

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.at_nodes
#print axioms Kasumi.Buried.Hermite.form_add
#print axioms Kasumi.Buried.Hermite.simple
#print axioms Kasumi.Buried.Hermite.evaluated
#print axioms Kasumi.Buried.Hermite.energy_roots
