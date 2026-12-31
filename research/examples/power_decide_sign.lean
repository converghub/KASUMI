import power_decide_arithmetic
import Mathlib.Data.Real.Sqrt

/-! Exact sign and interval tests with real quadratic endpoints.

At either inward endpoint we move to the first nonzero derivative,
taking account of the direction. Two signed sums count negative
values at stationary sites. A third distinguishes vanishing values.
Neither enumeration nor approximation of real roots is necessary.
A one-chain shortcut detects root-free positive intervals and simple crossings. -/

namespace Kasumi.Onset.Power.Decision
open Set Filter Polynomial
open scoped Topology

/-- An endpoint of the form base + coeff times the square root of rad. -/
structure Point where
  base : ℚ
  coeff : ℚ
  rad : ℚ

def rat (x : ℚ) : Point := ⟨x,0,0⟩

noncomputable def unpack (d : ℚ) (v : ℚ × ℚ) : ℝ := v.1 + v.2 * Real.sqrt d
noncomputable def point (x : Point) := unpack x.rad (x.base,x.coeff)

def rationalSign (a : ℚ) : ℤ := if a < 0 then -1 else if a = 0 then 0 else 1

def exactSign (d : ℚ) (v : ℚ × ℚ) : ℤ :=
  let a := v.1
  let b := v.2
  if d=0 ∨ b=0 then rationalSign a
  else if 0 < b then
    if 0 ≤ a then 1 else rationalSign (d*b^2 - a^2)
  else if a ≤ 0 then -1 else rationalSign (a^2 - d*b^2)

def push (x : Point) (v : ℚ × ℚ) (a : ℚ) : ℚ × ℚ :=
  (v.1*x.base + v.2*x.coeff*x.rad + a,v.1*x.coeff + v.2*x.base)

def valueSign (x : Point) (p : Coeffs) :=
  exactSign x.rad (p.foldl (push x) (0,0))

theorem rat_value (x : ℚ) : point (rat x) = x := by simp [point,rat,unpack]

theorem rational_sign (a : ℚ) : tri a = rationalSign a := by
  simp [rationalSign,tri]

theorem exact_sign {d : ℚ} (h : 0 ≤ d) (v : ℚ × ℚ) :
    tri (unpack d v) = exactSign d v := by
  obtain ⟨a,b⟩ := v
  simp only [unpack,exactSign]
  split
  next e =>
    rcases e with e|e
    · simp [e,rational_sign]
    simp [e,rational_sign]
  next e =>
    have v := Real.sqrt_pos.mpr (Rat.cast_pos.mpr (lt_of_le_of_ne h
      (Ne.symm fun g => e (Or.inl g))) : 0 < (d:ℝ))
    have w := Real.sq_sqrt (Rat.cast_nonneg.mpr h)
    split
    next hb =>
      have u : 0 < (b:ℝ)*Real.sqrt d := mul_pos (Rat.cast_pos.mpr hb) v
      split
      next ha => exact tri_pos (add_pos_of_nonneg_of_pos (Rat.cast_nonneg.mpr ha) u)
      next ha =>
        have hn : (a:ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
        have f := tri_pos (sub_pos.mpr (hn.trans u))
        rw [← rational_sign,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_pow,
          ← mul_one (tri (_+_)),← f,← tri_mul]
        congr 1
        rw [← w,Real.sqrt_sq v.le]
        ring
    next hb =>
      have h₀ := lt_of_le_of_ne (le_of_not_gt hb) fun z => e (Or.inr z)
      have u : (b:ℝ)*Real.sqrt d < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast h₀) v
      split
      next ha => exact tri_neg (add_neg_of_nonpos_of_neg (Rat.cast_nonpos.mpr ha) u)
      next ha =>
        have f := tri_pos (sub_pos.mpr (u.trans (Rat.cast_pos.mpr (lt_of_not_ge ha))))
        rw [← rational_sign,Rat.cast_sub,Rat.cast_pow,Rat.cast_mul,Rat.cast_pow,
          ← mul_one (tri (_+_)),← f,← tri_mul]
        congr 1
        rw [← w,Real.sqrt_sq v.le]
        ring

theorem push_eq {x : Point} (h : 0 ≤ x.rad) (v : ℚ × ℚ) (a : ℚ) :
    unpack x.rad (push x v a) = unpack x.rad v * point x + a := by
  simp only [unpack,push,point,Rat.cast_add,Rat.cast_mul]
  linear_combination -((v.2:ℝ)*x.coeff) * Real.sq_sqrt (Rat.cast_nonneg.mpr h)

theorem horner {x : Point} (h : 0 ≤ x.rad) (p : Coeffs) (v : ℚ × ℚ) :
    unpack x.rad (p.foldl (push x) v) =
      unpack x.rad v * point x ^ p.length + (poly p).eval (point x) := by
  induction p generalizing v with
  | nil => simp [poly]
  | cons a p ih =>
    rw [List.foldl_cons,ih,push_eq h,List.length_cons,pow_succ,poly,eval_add,eval_mul,eval_C,
      eval_pow,eval_X]
    ring

theorem read_sign {x : Point} (h : 0 ≤ x.rad) (p : Coeffs) :
    tri ((poly p).eval (point x)) = valueSign x p := by
  rw [valueSign,← exact_sign h,horner h]
  simp [unpack]

def inward (x : Point) (dir : ℤ) : ℕ → Coeffs → ℤ
  | 0, _ => 0
  | n+1, p =>
    let s := valueSign x p
    if s=0 then dir * inward x dir n (derive p) else s

def rightSign (x : Point) (p : Coeffs) := inward x 1 p.length p
def leftSign (x : Point) (p : Coeffs) := inward x (-1) p.length p

theorem right_step {u : ℝ} {p : ℝ[X]} {s : ℤ} (hp : p.eval u = 0)
    (h : ∀ᶠ t in 𝓝[>] u, tri ((derivative p).eval t) = s) :
    ∀ᶠ t in 𝓝[>] u, tri (p.eval t) = s := by
  obtain ⟨v,hv,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hv] with t ht
  obtain ⟨a,ha,e⟩ := exists_hasDerivAt_eq_slope (fun x => p.eval x)
    (fun x => (derivative p).eval x) ht.1
    (continuous_iff_continuousAt.mpr (poly_cont p)).continuousOn (fun x _ => p.hasDerivAt x)
  have a₀ : tri ((derivative p).eval a) = s := k ⟨ha.1,ha.2.trans ht.2⟩
  rw [hp,sub_zero,eq_div_iff (sub_pos.mpr ht.1).ne'] at e
  rw [← e,tri_mul,a₀,tri_pos (sub_pos.mpr ht.1),mul_one]

theorem left_step {u : ℝ} {p : ℝ[X]} {s : ℤ} (hp : p.eval u = 0)
    (h : ∀ᶠ t in 𝓝[<] u, tri ((derivative p).eval t) = s) :
    ∀ᶠ t in 𝓝[<] u, tri (p.eval t) = -1*s := by
  obtain ⟨v,hv,k⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT hv] with t ht
  obtain ⟨a,ha,e⟩ := exists_hasDerivAt_eq_slope (fun x => p.eval x)
    (fun x => (derivative p).eval x) ht.2
    (continuous_iff_continuousAt.mpr (poly_cont p)).continuousOn (fun x _ => p.hasDerivAt x)
  have a₀ : tri ((derivative p).eval a) = s := k ⟨ht.1.trans ha.1,ha.2⟩
  rw [hp,zero_sub,eq_div_iff (sub_pos.mpr ht.2).ne'] at e
  rw [neg_eq_iff_eq_neg.mp e.symm,neg_eq_neg_one_mul,tri_mul,tri_neg (by norm_num : (-1:ℝ)<0),
    tri_mul,a₀,tri_pos (sub_pos.mpr ht.2),mul_one]

theorem inward_sign {x : Point} (hx : 0 ≤ x.rad) {n : ℕ} {p : Coeffs} (h : p.length ≤ n) :
    (∀ᶠ t in 𝓝[>] (point x), tri ((poly p).eval t) = inward x 1 n p) ∧
    (∀ᶠ t in 𝓝[<] (point x), tri ((poly p).eval t) = inward x (-1) n p) := by
  induction n generalizing p with
  | zero =>
    have v := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [v,poly,tri_zero,inward]
  | succ n ih =>
    rw [inward,inward]
    by_cases e : valueSign x p = 0
    · have a : (poly p).eval (point x) = 0 := by
        by_contra b
        exact tri_ne b ((read_sign hx p).trans e)
      obtain ⟨u,v⟩ := ih (p:=derive p) (by rw [derive_length];omega)
      rw [poly_derive] at u v
      simpa only [e,if_true,one_mul] using And.intro (right_step a u) (left_step a v)
    have a : (poly p).eval (point x) ≠ 0 := by
      rw [← read_sign hx p] at e
      exact fun u => e (by rw [u,tri_zero])
    have t := same_sign (poly_cont (poly p) (point x)) a
    rw [read_sign hx] at t
    simp only [if_neg e]
    exact ⟨t.filter_mono nhdsWithin_le_nhds,t.filter_mono nhdsWithin_le_nhds⟩

def query (x y : Point) (p r : Coeffs) :=
  let l := signedPairs p r
  score (leftSign y) l - score (rightSign x) l

theorem query_correct {x y : Point} (hx : 0 ≤ x.rad) (hy : 0 ≤ y.rad) (h : point x < point y)
    (p r : Coeffs) :
    query x y p r = 2 * ∑ z ∈ (poly p).roots.toFinset.filter
      (fun z => point x < z ∧ z < point y), tri ((poly r).eval z) :=
  query_sum (signed_chain p r) h
    (endpoint_score (sg:=rightSign x) (fun p => (inward_sign hx (p:=p) le_rfl).1) _)
    (endpoint_score (sg:=leftSign y) (fun p => (inward_sign hy (p:=p) le_rfl).2) _)

theorem tri_nonnegative {v : ℝ} : 0 ≤ tri v ↔ 0 ≤ v := by
  rcases lt_trichotomy v 0 with h|rfl|h
  · rw [tri_neg h]
    exact iff_of_false (by norm_num) (not_le.mpr h)
  · simp [tri_zero]
  rw [tri_pos h]
  exact iff_of_true (by norm_num) h.le

theorem tri_vanishes {v : ℝ} : tri v = 0 ↔ v = 0 :=
  ⟨fun h => by_contra fun n => tri_ne n h,fun e => e ▸ tri_zero⟩

theorem tri_slack (v : ℝ) : 0 ≤ tri v * tri v - tri v ∧
    (tri v * tri v - tri v = 0 ↔ 0 ≤ v) := by
  rw [← tri_nonnegative]
  unfold tri
  split_ifs <;> norm_num

theorem tri_loss (v : ℝ) : 0 ≤ 1 - tri v * tri v ∧
    (1 - tri v * tri v = 0 ↔ v ≠ 0) := by
  by_cases e : v = 0
  · simp [e,tri_zero]
  simp [e,tri_sq e]

variable {x y : Point}

theorem nonneg_at_roots (hx : 0 ≤ x.rad) (hy : 0 ≤ y.rad) (h : point x < point y)
    (p r : Coeffs) :
    query x y p (times r r) = query x y p r ↔
      ∀ z ∈ (poly p).roots.toFinset.filter (fun z => point x < z ∧ z < point y),
        0 ≤ (poly r).eval z := by
  simp only [query_correct hx hy h,poly_times,eval_mul,tri_mul,mul_right_inj' (by norm_num : (2:ℤ) ≠ 0)]
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => (tri_slack _).1)]
  simp only [(tri_slack _).2]

theorem nonzero_at_roots (hx : 0 ≤ x.rad) (hy : 0 ≤ y.rad) (h : point x < point y)
    (p r : Coeffs) :
    query x y p [1] = query x y p (times r r) ↔
      ∀ z ∈ (poly p).roots.toFinset.filter (fun z => point x < z ∧ z < point y),
        (poly r).eval z ≠ 0 := by
  simp only [query_correct hx hy h,poly_times,eval_mul,tri_mul,poly_single,Rat.cast_one,
    eval_C,tri_pos (by norm_num : (0:ℝ)<1),mul_right_inj' (by norm_num : (2:ℤ) ≠ 0)]
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => (tri_loss _).1)]
  simp only [(tri_loss _).2]

/-- Check every stationary point in the open interval, even when
the stationary polynomial has repeated roots or is identically zero. -/
def tests (x y : Point) (p : Coeffs) : Bool :=
  decide (0 ≤ valueSign x p) && decide (query x y (derive p) (times p p) = query x y (derive p) p)

def touches (x y : Point) (p : Coeffs) : Bool :=
  decide (valueSign x p = 0) ||
    decide (query x y (derive p) [1] ≠ query x y (derive p) (times p p))

noncomputable def sites (x y : Point) (p : ℝ[X]) :=
  insert (point x) ((derivative p).roots.toFinset.filter (fun z => point x < z ∧ z < point y))

theorem tests_iff (hx : 0 ≤ x.rad) (hy : 0 ≤ y.rad) (h : point x < point y)
    (p : Coeffs) :
    tests x y p = true ↔ ∀ z ∈ sites x y (poly p), 0 ≤ (poly p).eval z := by
  rw [tests,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    ← read_sign hx,tri_nonnegative,nonneg_at_roots hx hy h,poly_derive,sites,Finset.forall_mem_insert]

theorem touches_iff (hx : 0 ≤ x.rad) (hy : 0 ≤ y.rad) (h : point x < point y)
    (p : Coeffs) :
    touches x y p = true ↔ ∃ z ∈ sites x y (poly p), (poly p).eval z = 0 := by
  rw [touches,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    ← read_sign hx,tri_vanishes,ne_eq,nonzero_at_roots hx hy h,poly_derive,sites,Finset.exists_mem_insert]
  push_neg
  rfl

/-- Nonnegativity over the closed interval. The two endpoints may
belong to different real quadratic fields. -/
def onInterval (x y : Point) (p : Coeffs) : Bool :=
  decide (0 ≤ valueSign y p) && tests x y p

theorem on_interval_iff {x y : Point} (hx : 0 ≤ x.rad) (hy : 0 ≤ y.rad)
    (h : point x < point y) (p : Coeffs) :
    onInterval x y p = true ↔ ∀ z ∈ Icc (point x) (point y), 0 ≤ (poly p).eval z := by
  rw [onInterval,Bool.and_eq_true,decide_eq_true_eq,← read_sign hy,tri_nonnegative,tests_iff hx hy h]
  constructor
  · rintro ⟨b,e⟩
    have a := e _ (Finset.mem_insert_self _ _)
    have c : Continuous (fun t => (poly p).eval t) :=
      continuous_iff_continuousAt.mpr (poly_cont _)
    obtain ⟨t,ht,u⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.le) c.continuousOn
    suffices 0 ≤ (poly p).eval t from fun _ hw => this.trans (u hw)
    rcases ht.1.eq_or_lt with rfl|l
    · exact a
    rcases ht.2.eq_or_lt with rfl|r
    · exact b
    by_cases d : derivative (poly p) = 0
    · have v := eq_C_of_derivative_eq_zero d
      rw [v,eval_C]
      rwa [v,eval_C] at a
    have v := (u.isLocalMin (Icc_mem_nhds l r)).hasDerivAt_eq_zero ((poly p).hasDerivAt t)
    have w : t ∈ (derivative (poly p)).roots := (mem_roots d).mpr v
    exact e t (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr w,l,r⟩))
  intro a
  refine ⟨a _ (right_mem_Icc.mpr h.le),fun t ht => a _ ?_⟩
  rcases Finset.mem_insert.mp ht with rfl|v
  · exact left_mem_Icc.mpr h.le
  exact Ioo_subset_Icc_self (Finset.mem_filter.mp v).2

section Simple

def reachesConstant : Pairs → Bool
  | [] => false
  | (_,p)::ps => decide (p.length = 1) || reachesConstant ps

theorem common_stays {x : ℝ} {p q : Coeffs}
    (hp : (poly p).eval x = 0) (hq : (poly q).eval x = 0) (n : ℕ) :
    reachesConstant (steps n p q) = false := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [steps]
    cases e : strip q with
    | nil => rfl
    | cons b s =>
      have h := strip_head e
      rw [← poly_strip q,e] at hq
      have ns : (b::s).length ≠ 1 := by
        cases s with
        | nil => simp [poly_single,h] at hq
        | cons => simp
      obtain ⟨c,_,k,f⟩ := next_formula p h s
      have h₀ : (poly (successor p b s)).eval x = 0 := by
        rw [f]
        simp [hp,hq]
      rw [reachesConstant,ih hq h₀,decide_eq_false ns,Bool.false_or]

theorem coprime_test {x : ℝ} {p : Coeffs}
    (h : reachesConstant (signedPairs p [1]) = true) (e : (poly p).eval x = 0) :
    (derivative (poly p)).eval x ≠ 0 := by
  intro t
  have w : (poly (times (derive p) [1])).eval x = 0 := by
    rw [poly_times,poly_derive,eval_mul,t,zero_mul]
  rw [signedPairs,common_stays e w] at h
  contradiction

theorem count_roots {x y : Point} (hx : 0 ≤ x.rad) (hy : 0 ≤ y.rad)
    (h : point x < point y) (p : Coeffs) :
    query x y p [1] = 0 ↔
      ∀ t ∈ Ioo (point x) (point y), t ∉ (poly p).roots := by
  rw [query_correct hx hy h]
  simp only [poly_single,Rat.cast_one,eval_C,tri_pos zero_lt_one,Finset.sum_const,nsmul_eq_mul,
    mul_one,mul_eq_zero,OfNat.ofNat_ne_zero,false_or,Nat.cast_eq_zero,Finset.card_eq_zero]
  rw [Finset.eq_empty_iff_forall_not_mem]
  simp only [Finset.mem_filter,Multiset.mem_toFinset,mem_Ioo]
  exact ⟨fun v t k e => v t ⟨e,k⟩,fun v t e => v t e.2 e.1⟩

theorem no_roots {p : ℝ[X]} {x y : ℝ}
    (hp : 0 < p.eval x) (f : ∀ t ∈ Ioo x y, t ∉ p.roots) :
    ∀ t ∈ Icc x y, 0 ≤ p.eval t := by
  intro t ht
  by_contra! g
  have c := continuous_iff_continuousAt.mpr (poly_cont p)
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc' ht.1 c.continuousOn
    (show (0:ℝ) ∈ Icc (p.eval t) (p.eval x) from ⟨g.le,hp.le⟩)
  have l : x < u := hu.1.lt_of_ne (fun a => hp.ne' (a.symm ▸ e))
  have v : u < t := hu.2.lt_of_ne (fun a => g.ne (a ▸ e))
  have h₀ : p ≠ 0 := by intro a; rw [a,eval_zero] at hp; exact lt_irrefl _ hp
  exact f u ⟨l,v.trans_le ht.2⟩ ((mem_roots h₀).mpr e)

theorem simple_crossing {x y : Point} (hx : 0 ≤ x.rad) (hy : 0 ≤ y.rad)
    (h : point x < point y) (p : Coeffs)
    (s : reachesConstant (signedPairs p [1]) = true)
    (u : ∀ t ∈ Icc (point x) (point y), 0 ≤ (poly p).eval t) : query x y p [1] = 0 := by
  refine (count_roots hx hy h p).mpr ?_
  intro t ht a
  have hp : poly p ≠ 0 := by intro z; simp [z] at a
  have e : (poly p).eval t = 0 := (mem_roots hp).mp a
  have k : IsMinOn (fun r => (poly p).eval r) (Icc (point x) (point y)) t :=
    fun w hw => e.trans_le (u w hw)
  exact coprime_test s e ((k.isLocalMin (Icc_mem_nhds ht.1 ht.2)).hasDerivAt_eq_zero ((poly p).hasDerivAt t))

end Simple

/-- With a positive left value, count roots of the polynomial
itself first. A nonempty count refutes nonnegativity if the chain
certifies that every real root is simple. For other cases keep the
stationary-value test, including multiple roots and zero polynomials. -/
def rapid (x y : Point) (p : Coeffs) : Bool :=
  if 0 < valueSign x p then
    let l := signedPairs p [1]
    if score (leftSign y) l - score (rightSign x) l = 0 then true
    else if reachesConstant l then false else onInterval x y p
  else onInterval x y p

theorem rapid_iff {x y : Point} (hx : 0 ≤ x.rad) (hy : 0 ≤ y.rad)
    (h : point x < point y) (p : Coeffs) :
    rapid x y p = true ↔ ∀ z ∈ Icc (point x) (point y), 0 ≤ (poly p).eval z := by
  rw [rapid]
  split
  · rename_i s
    have a : 0 < (poly p).eval (point x) := by
      rw [← read_sign hx p] at s
      exact (tri_nonnegative.mp s.le).lt_of_ne (fun e => s.ne (by rw [← e,tri_zero]))
    dsimp only
    split
    · rename_i k
      exact iff_of_true rfl (no_roots a ((count_roots hx hy h p).mp k))
    rename_i k
    split
    · rename_i v
      exact iff_of_false (by decide) (fun w => k (simple_crossing hx hy h p v w))
    exact on_interval_iff hx hy h p
  exact on_interval_iff hx hy h p

end Kasumi.Onset.Power.Decision

#print axioms Kasumi.Onset.Power.Decision.rat_value
#print axioms Kasumi.Onset.Power.Decision.rational_sign
#print axioms Kasumi.Onset.Power.Decision.exact_sign
#print axioms Kasumi.Onset.Power.Decision.push_eq
#print axioms Kasumi.Onset.Power.Decision.horner
#print axioms Kasumi.Onset.Power.Decision.read_sign
#print axioms Kasumi.Onset.Power.Decision.right_step
#print axioms Kasumi.Onset.Power.Decision.left_step
#print axioms Kasumi.Onset.Power.Decision.inward_sign
#print axioms Kasumi.Onset.Power.Decision.query_correct
#print axioms Kasumi.Onset.Power.Decision.tri_nonnegative
#print axioms Kasumi.Onset.Power.Decision.tri_vanishes
#print axioms Kasumi.Onset.Power.Decision.tri_slack
#print axioms Kasumi.Onset.Power.Decision.tri_loss
#print axioms Kasumi.Onset.Power.Decision.nonneg_at_roots
#print axioms Kasumi.Onset.Power.Decision.nonzero_at_roots
#print axioms Kasumi.Onset.Power.Decision.tests_iff
#print axioms Kasumi.Onset.Power.Decision.touches_iff
#print axioms Kasumi.Onset.Power.Decision.on_interval_iff
#print axioms Kasumi.Onset.Power.Decision.common_stays
#print axioms Kasumi.Onset.Power.Decision.coprime_test
#print axioms Kasumi.Onset.Power.Decision.count_roots
#print axioms Kasumi.Onset.Power.Decision.no_roots
#print axioms Kasumi.Onset.Power.Decision.simple_crossing
#print axioms Kasumi.Onset.Power.Decision.rapid_iff
