import power_decide

/-! Exact choice for two strict univariate polynomial inequalities.

The clipped product has a positive interior maximum if neither
endpoint is a witness. Four signed sums recognize a joint positive
value there. In a subdivision with no endpoint witness the product
has two distinct roots. A sum over pair distances certifies the
termination of bisection without numerically separating the roots. -/

namespace Kasumi.Onset.Power.Decision
open Set Filter Polynomial
open scoped Topology

section Simultaneous

variable {p q : ℝ[X]} {x y z : ℝ}

def positiveAt (p q : ℝ[X]) (x : ℝ) : Prop := 0 < p.eval x ∧ 0 < q.eval x

def run (p q : ℝ[X]) (x y : ℝ) : Prop := ∃ t ∈ Icc x y, positiveAt p q t

theorem root_between (hp : ¬positiveAt p q x) (hz : positiveAt p q z)
    (he : x ≤ z) :
    ∃ s ∈ Ico x z, (p*q).eval s = 0 := by
  have c := (continuous_iff_continuousAt.mpr (poly_cont p)).min
    (continuous_iff_continuousAt.mpr (poly_cont q))
  have l : min (p.eval x) (q.eval x) ≤ 0 := le_of_not_gt (fun h => hp (lt_min_iff.mp h))
  have v := lt_min hz.1 hz.2
  obtain ⟨s,hs,u⟩ := intermediate_value_Icc he c.continuousOn
    (show (0:ℝ) ∈ Icc (min (p.eval x) (q.eval x)) (min (p.eval z) (q.eval z)) from ⟨l,v.le⟩)
  change min (p.eval s) (q.eval s) = 0 at u
  refine ⟨s,⟨hs.1,hs.2.lt_of_ne (fun e => v.ne' (e ▸ u))⟩,?_⟩
  rcases le_total (p.eval s) (q.eval s) with a|a
  · rw [min_eq_left a] at u
    rw [eval_mul,u,zero_mul]
  rw [min_eq_right a] at u
  rw [eval_mul,u,mul_zero]

theorem roots_around (a : ¬ positiveAt p q x) (b : ¬ positiveAt p q y)
    (hz : z ∈ Icc x y) (u : positiveAt p q z) :
    ∃ s ∈ (p*q).roots, ∃ t ∈ (p*q).roots, s < t ∧ t-s ≤ y-x := by
  have k : p*q ≠ 0 := by
    have v : 0 < (p*q).eval z := by rw [eval_mul];exact mul_pos u.1 u.2
    intro h
    rw [h,eval_zero] at v
    exact lt_irrefl _ v
  obtain ⟨s,hs,es⟩ := root_between a u hz.1
  have c := (continuous_iff_continuousAt.mpr (poly_cont p)).min
    (continuous_iff_continuousAt.mpr (poly_cont q))
  have l : min (p.eval y) (q.eval y) ≤ 0 := le_of_not_gt (fun h => b (lt_min_iff.mp h))
  have v := lt_min u.1 u.2
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc' hz.2 c.continuousOn
    (show (0:ℝ) ∈ Icc (min (p.eval y) (q.eval y)) (min (p.eval z) (q.eval z)) from ⟨l,v.le⟩)
  change min (p.eval t) (q.eval t) = 0 at et
  refine ⟨s,(mem_roots k).mpr es,t,(mem_roots k).mpr ?_,hs.2.trans_le ht.1,sub_le_sub ht.2 hs.1⟩
  change (p*q).eval t = 0
  rcases le_total (p.eval t) (q.eval t) with e|e
  · rw [min_eq_left e] at et
    rw [eval_mul,et,zero_mul]
  rw [min_eq_right e] at et
  rw [eval_mul,et,mul_zero]

theorem stationary_pair (a : ¬ positiveAt p q x) (b : ¬ positiveAt p q y) :
    run p q x y ↔
      ∃ t ∈ (derivative (p*q)).roots.toFinset.filter (fun t => x < t ∧ t < y), positiveAt p q t := by
  refine ⟨fun h => ?_,fun ⟨t,ht,u⟩ => ⟨t,Ioo_subset_Icc_self (Finset.mem_filter.mp ht).2,u⟩⟩
  obtain ⟨z,hz,u⟩ := h
  let f := fun t : ℝ => max 0 (p.eval t) * max 0 (q.eval t)
  have c : Continuous f :=
    (continuous_const.max (continuous_iff_continuousAt.mpr (poly_cont p))).mul
      (continuous_const.max (continuous_iff_continuousAt.mpr (poly_cont q)))
  obtain ⟨t,ht,w⟩ := isCompact_Icc.exists_isMaxOn ⟨z,hz⟩ c.continuousOn
  have r : 0 < f t := lt_of_lt_of_le (by
    simp only [f,max_eq_right u.1.le,max_eq_right u.2.le]
    exact mul_pos u.1 u.2) (w hz)
  have vp : 0 < p.eval t := by
    by_contra! h
    simp [f,max_eq_left h] at r
  have vq : 0 < q.eval t := by
    by_contra! h
    simp [f,max_eq_left h] at r
  have l := ht.1.lt_of_ne (fun h => a (h.symm ▸ (show positiveAt p q t from ⟨vp,vq⟩)))
  have g := ht.2.lt_of_ne (fun h => b (h ▸ (show positiveAt p q t from ⟨vp,vq⟩)))
  have d : derivative (p*q) ≠ 0 := by
    intro h
    obtain ⟨s,_,e⟩ := root_between a u hz.1
    have k : 0 < (p*q).eval z := by rw [eval_mul]; exact mul_pos u.1 u.2
    rw [eq_C_of_derivative_eq_zero h,eval_C] at k e
    exact k.ne' e
  have v : IsLocalMax (fun t => (p*q).eval t) t := by
    filter_upwards [Icc_mem_nhds l g,(poly_cont p t).eventually (lt_mem_nhds vp),
      (poly_cont q t).eventually (lt_mem_nhds vq)] with s hs hp hq
    have k : f s ≤ f t := w hs
    simp only [f,max_eq_right (le_of_lt hp),max_eq_right (le_of_lt hq),max_eq_right vp.le,
      max_eq_right vq.le] at k
    simpa only [eval_mul] using k
  exact ⟨t,Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots d).mpr
    (v.hasDerivAt_eq_zero ((p*q).hasDerivAt t))),l,g⟩,vp,vq⟩

end Simultaneous

section Signs

variable {p q : Coeffs} {a b : ℚ}

def ballot (u v : ℤ) := u*v + u*v*u + u*v*v + u*v*(u*v)

theorem ballot_spec (u v : ℝ) : 0 ≤ ballot (tri u) (tri v) ∧
    (ballot (tri u) (tri v) ≠ 0 ↔ 0 < u ∧ 0 < v) := by
  by_cases e : 0 < u ∧ 0 < v
  · norm_num [ballot,tri_pos e.1,tri_pos e.2,e]
  have k : ballot (tri u) (tri v) = 0 := by
    rcases not_and_or.mp e with a|b
    · rcases (le_of_not_gt a).eq_or_lt with rfl|l
      · simp [ballot,tri_zero]
      rw [ballot,tri_neg l]
      ring
    rcases (le_of_not_gt b).eq_or_lt with rfl|r
    · simp [ballot,tri_zero]
    rw [ballot,tri_neg r]
    ring
  simp [k,e]

def jointCount (a b : ℚ) (p q : Coeffs) :=
  let r := times p q
  let count := query (rat a) (rat b) (derive r)
  count r + count (times r p) + count (times r q) + count (times r r)

theorem joint_count (e : a < b) (p q : Coeffs) :
    jointCount a b p q = 2 * ∑ z ∈ (derivative (poly p*poly q)).roots.toFinset.filter
      (fun z => (a:ℝ) < z ∧ z < (b:ℝ)), ballot (tri ((poly p).eval z)) (tri ((poly q).eval z)) := by
  have k := query_correct (x:=rat a) (y:=rat b) (by simp [rat]) (by simp [rat])
    (by simpa [rat_value] using e)
  simp only [jointCount,k,poly_derive,poly_times,rat_value,eval_mul,tri_mul,← mul_add,
    ← Finset.sum_add_distrib,ballot]

theorem joint_iff (e : a < b) (p q : Coeffs) :
    jointCount a b p q ≠ 0 ↔
      ∃ t ∈ (derivative (poly p*poly q)).roots.toFinset.filter (fun t => (a:ℝ) < t ∧ t < (b:ℝ)),
        positiveAt (poly p) (poly q) t := by
  rw [joint_count e,ne_eq,mul_eq_zero,or_iff_right (by norm_num : (2:ℤ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => (ballot_spec _ _).1)]
  push_neg
  simp only [(ballot_spec _ _).2,positiveAt]

def hit (p q : Coeffs) (a : ℚ) := decide (0 < valueSign (rat a) p ∧ 0 < valueSign (rat a) q)

theorem read_positive (a : ℚ) (p : Coeffs) : 0 < valueSign (rat a) p ↔ 0 < (poly p).eval (a:ℝ) := by
  rw [← read_sign (by simp [rat]),rat_value,lt_iff_le_and_ne,tri_nonnegative,
    ne_comm,ne_eq,tri_vanishes,← ne_eq,ne_comm,← lt_iff_le_and_ne]

theorem hit_iff : hit p q a = true ↔ positiveAt (poly p) (poly q) (a:ℝ) := by
  rw [hit,decide_eq_true_eq,read_positive,read_positive,positiveAt]

def throughout (p : Coeffs) (a b : ℚ) :=
  decide (0 < valueSign (rat a) p) && decide (0 < valueSign (rat b) p) &&
    decide (query (rat a) (rat b) p [1] = 0)

theorem throughout_pos (e : a < b) (h : throughout p a b = true) :
    ∀ t ∈ Icc (a:ℝ) (b:ℝ), 0 < (poly p).eval t := by
  rw [throughout,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    decide_eq_true_eq,read_positive,read_positive,count_roots (by simp [rat]) (by simp [rat])
      (by simpa [rat_value] using e),rat_value,rat_value] at h
  obtain ⟨⟨ha,hb⟩,r⟩ := h
  intro t ht
  rcases ht.1.eq_or_lt with g|l
  · exact g ▸ ha
  rcases ht.2.eq_or_lt with g|u
  · exact g.symm ▸ hb
  have v : poly p ≠ 0 := by intro k; rw [k,eval_zero] at ha; exact lt_irrefl _ ha
  exact (no_roots ha r t ht).lt_of_ne (fun z => r t ⟨l,u⟩ ((mem_roots v).mpr z.symm))

def nonpositive (p : Coeffs) (a b : ℚ) := rapid (rat a) (rat b) (weighted (-1) p)

theorem nonpositive_iff (e : a < b) (p : Coeffs) :
    nonpositive p a b = true ↔ ∀ t ∈ Icc (a:ℝ) (b:ℝ), (poly p).eval t ≤ 0 := by
  rw [nonpositive,rapid_iff (by simp [rat]) (by simp [rat]) (by simpa [rat_value] using e)]
  simp only [rat_value,poly_weighted,eval_mul,eval_C,Rat.cast_neg,Rat.cast_one,neg_one_mul,
    neg_nonneg]

/-- First eliminate a polynomial of constant strict sign.
Use all four signed sums for the remaining cases. -/
def jointInterior (p q : Coeffs) (a b : ℚ) :=
  if throughout p a b then !nonpositive q a b
  else !nonpositive p a b && decide (jointCount a b p q ≠ 0)

theorem joint_interior (e : a < b) (u : ¬positiveAt (poly p) (poly q) (a:ℝ))
    (v : ¬positiveAt (poly p) (poly q) (b:ℝ)) :
    jointInterior p q a b = true ↔ run (poly p) (poly q) a b := by
  rw [jointInterior]
  split
  next k =>
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,nonpositive_iff e]
    push_neg
    exact ⟨fun ⟨t,ht,j⟩ => ⟨t,ht,throughout_pos e k t ht,j⟩,
      fun ⟨t,ht,j⟩ => ⟨t,ht,j.2⟩⟩
  rw [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,nonpositive_iff e,
    decide_eq_true_eq,joint_iff e,← stationary_pair u v]
  exact and_iff_right_of_imp (fun ⟨t,ht,j⟩ k => not_le.mpr j.1 (k t ht))

/-- Joint strict positivity on a closed rational interval.
The interior test counts positive pairs at critical points of the product. -/
def reachable (p q : Coeffs) (a b : ℚ) :=
  hit p q a || hit p q b || hit p q ((a+b)/2) || jointInterior p q a b

theorem reachable_iff (e : a < b) (p q : Coeffs) :
    reachable p q a b = true ↔ run (poly p) (poly q) a b := by
  have w : (a:ℝ) < b := Rat.cast_lt.mpr e
  rw [reachable,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true,hit_iff,hit_iff,hit_iff]
  by_cases u : positiveAt (poly p) (poly q) (a:ℝ)
  · exact iff_of_true (.inl (.inl (.inl u))) ⟨_,left_mem_Icc.mpr w.le,u⟩
  by_cases v : positiveAt (poly p) (poly q) (b:ℝ)
  · exact iff_of_true (.inl (.inl (.inr v))) ⟨_,right_mem_Icc.mpr w.le,v⟩
  rw [or_iff_left v,or_iff_right u,joint_interior e u v]
  refine or_iff_right_of_imp fun h => ⟨_,?_,h⟩
  push_cast
  constructor <;> linarith only [w]

end Signs

section Measure

variable {p q : ℝ[X]} {x y : ℝ}

/-- Proof-only measure. Neither real roots nor distances enter the
implementation. Terms from identical roots are zero by convention. -/
noncomputable def separation (p : ℝ[X]) (length : ℝ) : ℕ :=
  ∑ v ∈ p.roots.toFinset ×ˢ p.roots.toFinset, ⌊length / |v.2-v.1|⌋₊

theorem floor_half {u : ℝ} (h : 1 ≤ u) : ⌊u/2⌋₊ < ⌊u⌋₊ := by
  have b := (Nat.one_le_floor_iff u).mpr h
  have e : 2*⌊u/2⌋₊ ≤ ⌊u⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.floor_le (by linarith only [h] : 0 ≤ u/2)]
  omega

theorem separation_drop (a : ¬positiveAt p q x) (b : ¬positiveAt p q y)
    (h : run p q x y) {w : ℝ} (e : w = (y-x)/2) :
    separation (p*q) w < separation (p*q) (y-x) := by
  obtain ⟨z,hz,u⟩ := h
  obtain ⟨s,hs,t,ht,l,v⟩ := roots_around a b hz u
  have hw : w ≤ y-x := by linarith only [e,v,l]
  refine Finset.sum_lt_sum
    (fun _ _ => Nat.floor_mono (div_le_div_of_nonneg_right hw (abs_nonneg _)))
    ⟨(s,t),Finset.mem_product.mpr
      ⟨Multiset.mem_toFinset.mpr hs,Multiset.mem_toFinset.mpr ht⟩,?_⟩
  dsimp only
  rw [e,abs_of_pos (sub_pos.mpr l),div_right_comm]
  exact floor_half ((one_le_div (sub_pos.mpr l)).mpr v)

end Measure

section Locate

variable {p q : Coeffs} {a b c : ℚ}

theorem cut_right (e : a < c) (g : ¬ reachable p q a c = true)
    (h : run (poly p) (poly q) a b) : run (poly p) (poly q) c b := by
  obtain ⟨x,hx,u⟩ := h
  refine ⟨x,⟨le_of_not_gt fun w => ?_,hx.2⟩,u⟩
  exact g ((reachable_iff e p q).mpr ⟨x,⟨hx.1,w.le⟩,u⟩)

/-- Produce a rational witness by certified subdivision.
No lower bound on the length of a positive interval is required. -/
def locate (p q : Coeffs) (a b : ℚ) (e : a < b) (h : run (poly p) (poly q) a b) :
    {x : ℚ // x ∈ Icc a b ∧ positiveAt (poly p) (poly q) (x:ℝ)} :=
  if l : hit p q a then
    ⟨a,left_mem_Icc.mpr e.le,hit_iff.mp l⟩
  else if r : hit p q b then
    ⟨b,right_mem_Icc.mpr e.le,hit_iff.mp r⟩
  else
    let c := (a+b)/2
    have ac : a < c := by unfold c; linarith only [e]
    have cb : c < b := by unfold c; linarith only [e]
    if m : hit p q c then
      ⟨c,⟨ac.le,cb.le⟩,hit_iff.mp m⟩
    else if g : reachable p q a c then
      let t := locate p q a c ac ((reachable_iff ac p q).mp g)
      ⟨t.val,Icc_subset_Icc_right cb.le t.property.1,t.property.2⟩
    else
      let t := locate p q c b cb (cut_right ac g h)
      ⟨t.val,Icc_subset_Icc_left ac.le t.property.1,t.property.2⟩
termination_by separation (poly p*poly q) ((b:ℝ)-a)
decreasing_by
  all_goals
    refine separation_drop (mt hit_iff.mpr l) (mt hit_iff.mpr r) h ?_
    push_cast
    ring

/-- Search for simultaneous strict positivity over a rational interval. -/
def witness (p q : Coeffs) (a b : ℚ) : Option ℚ :=
  if e : a < b then
    if g : reachable p q a b then some (locate p q a b e ((reachable_iff e p q).mp g)).val
    else none
  else none

theorem witness_iff :
    (∃ t, witness p q a b = some t) ↔ a < b ∧ run (poly p) (poly q) a b := by
  rw [witness]
  split
  next e =>
    split
    next g => simp [e,(reachable_iff e p q).mp g]
    next g => simp [mt (reachable_iff e p q).mpr g]
  next e => simp [e]

theorem witness_sound {t : ℚ} (h : witness p q a b = some t) :
    t ∈ Icc a b ∧ positiveAt (poly p) (poly q) (t:ℝ) := by
  rw [witness] at h
  split at h
  next e =>
    split at h
    next g =>
      rw [← Option.some.inj h]
      exact (locate p q a b e ((reachable_iff e p q).mp g)).property
    contradiction
  contradiction

end Locate

end Kasumi.Onset.Power.Decision

#print axioms Kasumi.Onset.Power.Decision.root_between
#print axioms Kasumi.Onset.Power.Decision.roots_around
#print axioms Kasumi.Onset.Power.Decision.stationary_pair
#print axioms Kasumi.Onset.Power.Decision.ballot_spec
#print axioms Kasumi.Onset.Power.Decision.joint_count
#print axioms Kasumi.Onset.Power.Decision.joint_iff
#print axioms Kasumi.Onset.Power.Decision.read_positive
#print axioms Kasumi.Onset.Power.Decision.hit_iff
#print axioms Kasumi.Onset.Power.Decision.throughout_pos
#print axioms Kasumi.Onset.Power.Decision.nonpositive_iff
#print axioms Kasumi.Onset.Power.Decision.joint_interior
#print axioms Kasumi.Onset.Power.Decision.reachable_iff
#print axioms Kasumi.Onset.Power.Decision.floor_half
#print axioms Kasumi.Onset.Power.Decision.separation_drop
#print axioms Kasumi.Onset.Power.Decision.cut_right
#print axioms Kasumi.Onset.Power.Decision.witness_iff
#print axioms Kasumi.Onset.Power.Decision.witness_sound
