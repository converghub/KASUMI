import SimplexAdvection
import SimplexBaryMoment

/-! Differentiate barycentric monomials along the RT0 directions.
Each incidence column subtracts one copy for every occurrence of its
opposite vertex coordinate in the differentiated factor. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def ray (f : Side I) (i : I) (x : Pt I) := x i - knot f i
def removed (r : Power (Side I)) (f : Side I) (x : Pt I) :=
  (r f : ℝ) * baryMon (lower r f) x

theorem ray_degree (f : Side I) (i : I) : Poly 1 (ray f i) :=
  poly_sub (poly_coord i) (poly_const _ _)

theorem rt_columns (δ : Side I → ℝ) (i : I) (x : Pt I) :
    rt δ i x = fact (Fintype.card I - 1) * ∑ f, δ f * ray f i x := by
  have ht : ∑ f : Side I, δ f = incidence δ := Fintype.sum_option _
  simp only [rt,ray,mul_sub,sum_sub_distrib,← sum_mul,ht]
  simp [knot]

theorem rt_direction (δ : Side I → ℝ) (p : Scalar I) (x : Pt I) :
    advect (rt δ) p x = fact (Fintype.card I-1) * ∑ f, δ f * advect (ray f) p x := by
  simp only [advect,rt_columns,mul_assoc,sum_mul,← mul_sum]
  rw [sum_comm (f := fun i f => δ f * (ray f i x * D i p x))]
  simp only [mul_sum,mul_assoc]

theorem ray_bary (f g : Side I) (x : Pt I) :
    advect (ray f) (bary g) x = bary g x - if g = f then 1 else 0 := by
  rw [← bary_knot g f]
  simp only [advect,(bary_der _ _ _).der,ray]
  cases g with
  | none =>
    simp only [bary,baryGrad,slack,mul_neg_one,sum_neg_distrib,sum_sub_distrib]
    ring
  | some i => simp [bary,baryGrad,coord]

omit [DecidableEq I] in
theorem bary_mon (r : Power (Side I)) (x : Pt I) :
    baryMon r x = mon r (fun f => bary f x) := rfl

theorem bary_raised (r : Power (Side I)) (f : Side I) :
    baryMon (raiseExp r f) = fun x => baryMon r x * bary f x :=
  funext fun x => raised_monomial r f (fun g => bary g x)

omit [Fintype I] in
theorem raise_lower {a : Power I} {i : I} (h : a i ≠ 0) : raiseExp (lower a i) i = a := by
  funext j
  by_cases he : j = i
  · simp [he,raiseExp,lower,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
  · simp [raiseExp,lower,he]

omit [Fintype I] in
theorem separate_lower (r : Power I) {i j : I} (h : i ≠ j) :
    lower (raiseExp r j) i = raiseExp (lower r i) j := by
  funext k
  by_cases hk : k = i
  · simp [hk,raiseExp,lower,h]
  · simp [hk,raiseExp,lower]

theorem removed_recover (r : Power (Side I)) (f : Side I) (x : Pt I) :
    removed r f x * bary f x = (r f : ℝ) * baryMon r x := by
  by_cases he : r f = 0
  · simp [removed,he]
  rw [removed,mul_assoc]
  have hb := congrFun (bary_raised (lower r f) f) x
  rw [raise_lower he] at hb
  exact congrArg ((r f : ℝ) * ·) hb.symm

theorem removed_step (r : Power (Side I)) (f g : Side I) (x : Pt I) :
    removed (raiseExp r g) f x =
      removed r f x * bary g x + (if f = g then baryMon r x else 0) := by
  by_cases h : f = g
  · subst g
    rw [removed_recover,removed,lower_raise]
    simp [raiseExp,add_mul]
  · rw [removed,separate_lower _ h,bary_raised]
    simp [removed,raiseExp,h,mul_assoc]

theorem ray_monomial (r : Power (Side I)) (f : Side I) (x : Pt I) :
    advect (ray f) (baryMon r) x = (total r : ℝ) * baryMon r x - removed r f x := by
  generalize he : total r = m
  induction m generalizing r with
  | zero =>
    have hr (g : Side I) : r g = 0 := Nat.eq_zero_of_le_zero (he ▸ exp_le r g)
    have hh : baryMon r = (fun _ => 1) := by funext y; simp [baryMon,hr]
    simp only [hh,advect_constant,removed,hr,Nat.cast_zero,zero_mul,sub_self]
  | succ m ih =>
    have hn : ∃ g, r g ≠ 0 := not_forall.mp (fun h => by simp [total,h] at he)
    obtain ⟨g,hg⟩ := hn
    let s := lower r g
    have h : total s = m := Nat.succ.inj ((lower_degree r g hg).trans he)
    rw [← show raiseExp s g = r from raise_lower hg,bary_raised,
      advect_product _ (poly_baryMon s) (poly_bary g)]
    simp only [ray_bary,ih s h,removed_step,Nat.cast_add,Nat.cast_one]
    by_cases hfg : f = g
    · simp only [hfg,if_true]; ring
    · simp only [if_neg hfg,if_neg (Ne.symm hfg)]; ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.ray_degree
#print axioms Kasumi.Simplex.rt_columns
#print axioms Kasumi.Simplex.rt_direction
#print axioms Kasumi.Simplex.ray_bary
#print axioms Kasumi.Simplex.bary_mon
#print axioms Kasumi.Simplex.bary_raised
#print axioms Kasumi.Simplex.raise_lower
#print axioms Kasumi.Simplex.separate_lower
#print axioms Kasumi.Simplex.removed_recover
#print axioms Kasumi.Simplex.removed_step
#print axioms Kasumi.Simplex.ray_monomial
