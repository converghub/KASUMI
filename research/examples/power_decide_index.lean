import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An open-interval Sturm–Tarski formula with positive scaling.

We use sums of sign products across adjacent members of a chain.
On passing an interior root, one local jump remains. The logarithmic
derivative gives the same contribution at a repeated root as at a
simple root. All other jumps cancel in pairs, even in the presence of
a common factor. The two inward limits exclude endpoint roots. -/

namespace Kasumi.Onset.Power.Decision
open Set Filter Polynomial
open scoped Topology

noncomputable section

variable {x a b : ℝ} {f g : ℝ → ℤ} {p q r : ℝ[X]}

def tri (x : ℝ) : ℤ := if x < 0 then -1 else if x = 0 then 0 else 1

theorem tri_neg (ha : a < 0) : tri a = -1 := if_pos ha

theorem tri_zero : tri 0 = 0 := by simp [tri]

theorem tri_pos (ha : 0 < a) : tri a = 1 := by simp [tri,not_lt.mpr ha.le,ha.ne']

theorem tri_mul (a b : ℝ) : tri (a*b) = tri a * tri b := by
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · rcases lt_trichotomy b 0 with hb|rfl|hb
    · rw [tri_pos (mul_pos_of_neg_of_neg ha hb),tri_neg ha,tri_neg hb]; norm_num
    · simp [tri_zero]
    rw [tri_neg (mul_neg_of_neg_of_pos ha hb),tri_neg ha,tri_pos hb,mul_one]
  · simp [tri_zero]
  rcases lt_trichotomy b 0 with hb|rfl|hb
  · rw [tri_neg (mul_neg_of_pos_of_neg ha hb),tri_pos ha,tri_neg hb,one_mul]
  · simp [tri_zero]
  rw [tri_pos (mul_pos ha hb),tri_pos ha,tri_pos hb,one_mul]

theorem tri_sq (ha : a ≠ 0) : tri a * tri a = 1 := by
  rw [← tri_mul,tri_pos (mul_self_pos.mpr ha)]

theorem tri_ne (ha : a ≠ 0) : tri a ≠ 0 :=
  left_ne_zero_of_mul (show tri a * tri a ≠ 0 by rw [tri_sq ha]; exact one_ne_zero)

theorem same_sign {v : ℝ → ℝ} (hv : ContinuousAt v x) (h : v x ≠ 0) :
    ∀ᶠ t in 𝓝 x, tri (v t) = tri (v x) := by
  rcases lt_or_gt_of_ne h with a|a
  · filter_upwards [hv.tendsto.eventually_lt_const a] with t ht using (tri_neg ht).trans (tri_neg a).symm
  filter_upwards [hv.tendsto.eventually_const_lt a] with t ht using (tri_pos ht).trans (tri_pos a).symm

theorem poly_cont (p : ℝ[X]) (x : ℝ) : ContinuousAt (fun t => p.eval t) x :=
  (p.hasDerivAt x).continuousAt

theorem punctured (x : ℝ) (hp : p ≠ 0) : ∀ᶠ t in 𝓝[≠] x, p.eval t ≠ 0 := by
  have u : IsClosed ({t | p.IsRoot t} \ {x}) := (finite_setOf_isRoot hp).diff.isClosed
  have h : x ∈ ({t | p.IsRoot t} \ {x})ᶜ := by simp
  filter_upwards [self_mem_nhdsWithin,(eventually_mem_set.mpr (u.isOpen_compl.mem_nhds h)).filter_mono
    nhdsWithin_le_nhds] with t ht ha
  exact fun e => ha ⟨e,ht⟩

/-- Punctured local constancy allows isolated zero factors in a signed chain. -/
def Quiet (x : ℝ) (f : ℝ → ℤ) := ∃ z, ∀ᶠ t in 𝓝[≠] x, f t = z

theorem quiet_add (hf : Quiet x f) (hg : Quiet x g) :
    Quiet x (fun t => f t+g t) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with t u v using congrArg₂ (·+·) u v

theorem quiet_sub (hf : Quiet x f) (hg : Quiet x g) :
    Quiet x (fun t => f t-g t) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a-b,?_⟩
  filter_upwards [ha,hb] with t u v using congrArg₂ (·-·) u v

theorem quiet_congr (hf : Quiet x f) (h : ∀ᶠ t in 𝓝[≠] x, f t = g t) : Quiet x g := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a,by filter_upwards [ha,h] with t ht u using u.symm.trans ht⟩

theorem quiet_global (h : ∀ x, Quiet x f) : ∃ z, ∀ x : ℝ, ∀ᶠ t in 𝓝[≠] x, f t = z := by
  unfold Quiet at h
  choose a ha using h
  have c : IsLocallyConstant a := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have v := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp (ha x))
    filter_upwards [v] with y hy
    by_cases e : y = x
    · rw [e]
    obtain ⟨t,ht,u,neq⟩ := ((ha y).and ((hy.and
      (eventually_mem_set.mpr (isOpen_compl_singleton.mem_nhds (show y ∈ ({x} : Set ℝ)ᶜ from e)))).filter_mono
        nhdsWithin_le_nhds)).exists
    exact ht.symm.trans (u neq)
  exact ⟨a 0,fun x => by rw [← c.apply_eq_of_preconnectedSpace x 0]; exact ha x⟩

end

noncomputable section

variable {p q r : ℝ[X]} {x c : ℝ} {f : ℝ → ℤ}

def pair (p q : ℝ[X]) (x : ℝ) := tri (p.eval x)*tri (q.eval x)

def Multiple (x : ℝ) (q p : ℝ[X]) :=
  ∃ u : ℝ → ℝ, ContinuousAt u x ∧ ∀ᶠ t in 𝓝 x, q.eval t = p.eval t * u t

/-- A chain is locally quiet wherever its second member is a continuous
multiple of its first. Swapping the two only costs the initial sign product. -/
def Chain (p q : ℝ[X]) (f : ℝ → ℤ) :=
  ∀ x, (Multiple x q p → Quiet x f) ∧
    (Multiple x p q → Quiet x (fun t => f t-pair p q t))

theorem last_chain (p : ℝ[X]) : Chain p 0 (fun _ => 0) := by
  intro x
  constructor
  · exact fun _ => ⟨0,Eventually.of_forall fun _ => rfl⟩
  exact fun _ => ⟨0,Eventually.of_forall fun _ => by simp [pair,tri_zero]⟩

theorem inverse_factor {u : ℝ → ℝ} (hu : ContinuousAt u x) (hn : u x ≠ 0)
    (hq : ∀ᶠ t in 𝓝 x, q.eval t = p.eval t * u t) : Multiple x p q := by
  refine ⟨fun t => (u t)⁻¹,hu.inv₀ hn,?_⟩
  filter_upwards [hq,hu.eventually_ne hn] with t h ht
  rw [h,mul_inv_cancel_right₀ ht]

theorem normal_pair {u : ℝ → ℝ} (hu : ContinuousAt u x) (hn : u x ≠ 0)
    (hq : ∀ᶠ t in 𝓝 x, q.eval t = p.eval t * u t) : Quiet x (pair p q) := by
  by_cases hp : p = 0
  · exact ⟨0,Eventually.of_forall fun _ => by simp [pair,hp,tri_zero]⟩
  refine ⟨tri (u x),?_⟩
  filter_upwards [punctured x hp,(hq.and (same_sign hu hn)).filter_mono nhdsWithin_le_nhds]
    with t ht e
  rw [pair,e.1,tri_mul,← mul_assoc,tri_sq ht,one_mul,e.2]

theorem reverse_step {k : ℝ[X]} (hr : r = C c*(k*q-p))
    (hf : Chain q r f) (h : Multiple x p q) : Quiet x f := by
  obtain ⟨u,hu,hp⟩ := h
  refine (hf x).1 ⟨fun t => c*(k.eval t-u t),continuousAt_const.mul ((poly_cont k x).sub hu),?_⟩
  filter_upwards [hp] with t ht
  simp only [hr,eval_mul,eval_sub,eval_C,ht]
  ring

theorem vanishing_step {k : ℝ[X]} (hc : 0 < c) (hr : r = C c*(k*q-p))
    (hf : Chain q r f) {u : ℝ → ℝ} (hu : ContinuousAt u x) (hz : u x = 0)
    (hq : ∀ᶠ t in 𝓝 x, q.eval t = p.eval t * u t) :
    Quiet x (fun t => pair p q t + f t) := by
  let d t := c * (k.eval t * u t - 1)
  have hd : ContinuousAt d x :=
    continuousAt_const.mul (((poly_cont k x).mul hu).sub continuousAt_const)
  have hs : d x < 0 := by simp [d,hz,hc]
  have e : ∀ᶠ t in 𝓝 x, r.eval t = p.eval t * d t := by
    filter_upwards [hq] with t ht
    simp only [hr,eval_mul,eval_sub,eval_C,ht,d]
    ring
  have m : Multiple x q r := by
    refine ⟨fun t => u t / d t,hu.div hd hs.ne,?_⟩
    filter_upwards [e,hq,hd.eventually_ne hs.ne] with t hy ht hy'
    rw [hy,ht,mul_assoc,mul_div_cancel₀ _ hy']
  refine quiet_congr ((hf x).2 m) ?_
  filter_upwards [(e.and (hd.tendsto.eventually_lt_const hs)).filter_mono nhdsWithin_le_nhds]
    with t ht
  simp only [pair,ht.1,tri_mul,tri_neg ht.2]
  ring

theorem next_chain {k : ℝ[X]} (hc : 0 < c) (hr : r = C c*(k*q-p))
    (hf : Chain q r f) : Chain p q (fun t => pair p q t + f t) := by
  intro x
  constructor
  · rintro ⟨u,hu,hq⟩
    by_cases h : u x = 0
    · exact vanishing_step hc hr hf hu h hq
    exact quiet_add (normal_pair hu h hq) (reverse_step hr hf (inverse_factor hu h hq))
  intro h
  simpa only [add_sub_cancel_left] using reverse_step hr hf h

end

noncomputable section

variable {p q r : ℝ[X]} {x c : ℝ} {f : ℝ → ℤ}

theorem regular (p : ℝ[X]) (hq : q.eval x ≠ 0) : Multiple x p q := by
  refine ⟨fun t => p.eval t / q.eval t,(poly_cont p x).div (poly_cont q x) hq,?_⟩
  filter_upwards [(poly_cont q x).eventually_ne hq] with t ht
  exact (mul_div_cancel₀ _ ht).symm

theorem factor_identity (a : ℝ[X]) (n : ℕ) (x : ℝ) :
    let p := (X-C x)^(n+1)*a
    (X-C x)*derivative p*a = p*(C ((n:ℝ)+1)*a+(X-C x)*derivative a) := by
  dsimp only
  rw [derivative_mul,derivative_pow_succ,derivative_sub,derivative_X,derivative_C,pow_succ]
  ring

/-- The pole of the logarithmic derivative of a polynomial at a
real root is simple, with positive residue even at multiple roots. -/
theorem log_factor (hp : p ≠ 0) (hx : p.eval x = 0) :
    ∃ u : ℝ → ℝ, ContinuousAt u x ∧ 0 < u x ∧
      ∀ᶠ t in 𝓝 x, (t-x) * (derivative p).eval t = p.eval t * u t := by
  obtain ⟨a,e,ha⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  have h : a.eval x ≠ 0 := mt dvd_iff_isRoot.mpr ha
  have hm := (rootMultiplicity_pos' (p:=p) (x:=x)).mpr ⟨hp,hx⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hn] at e
  let g := C ((n:ℝ)+1)*a+(X-C x)*derivative a
  refine ⟨fun t => g.eval t / a.eval t,(poly_cont g x).div (poly_cont a x) h,?_,?_⟩
  · simp only [g,eval_add,eval_mul,eval_C,eval_X,eval_sub,sub_self,zero_mul,add_zero]
    rw [mul_div_cancel_right₀ _ h]
    positivity
  filter_upwards [(poly_cont a x).eventually_ne h] with t ht
  rw [← mul_div_assoc,eq_div_iff ht]
  have k : (X-C x)*derivative p*a = p*g := by rw [e]; exact factor_identity a n x
  have v := congrArg (eval t) k
  simpa only [eval_mul,eval_sub,eval_X,eval_C] using v

theorem root_regular (hp : p ≠ 0) (hx : p.eval x = 0)
    (hr : r.eval x = 0) : Multiple x (derivative p*r) p := by
  obtain ⟨u,hu,_,e⟩ := log_factor hp hx
  obtain ⟨k,hk⟩ := (dvd_iff_isRoot.mpr hr : X-C x ∣ r)
  refine ⟨fun t => u t * k.eval t,hu.mul (poly_cont k x),?_⟩
  filter_upwards [e] with t ht
  rw [hk,eval_mul,eval_mul,eval_sub,eval_X,eval_C,← mul_assoc,mul_comm _ (t-x),ht,mul_assoc]

theorem root_pole (hp : p ≠ 0) (hx : p.eval x = 0) (hr : r.eval x ≠ 0) :
    Multiple x p (derivative p*r) ∧
    ∀ᶠ t in 𝓝[≠] x, pair p (derivative p*r) t = tri (r.eval x) * tri (t-x) := by
  obtain ⟨u,hu,a,e⟩ := log_factor hp hx
  have w : ∀ᶠ t in 𝓝 x, (t-x)*(derivative p*r).eval t = p.eval t*(u t*r.eval t) := by
    filter_upwards [e] with t ht
    rw [eval_mul,← mul_assoc,ht,mul_assoc]
  constructor
  · have v := hu.mul (poly_cont r x)
    have b := mul_ne_zero a.ne' hr
    refine ⟨fun t => (t-x)/(u t*r.eval t),(continuousAt_id.sub continuousAt_const).div v b,?_⟩
    filter_upwards [w,v.eventually_ne b] with t ht hm
    rw [← mul_div_assoc,mul_comm _ (t-x),ht,mul_div_cancel_right₀ _ hm]
  filter_upwards [punctured x hp,self_mem_nhdsWithin,
    w.filter_mono nhdsWithin_le_nhds,(same_sign hu a.ne').filter_mono nhdsWithin_le_nhds,
    (same_sign (poly_cont r x) hr).filter_mono nhdsWithin_le_nhds] with t ht neq v hu₀ hr₀
  have z := congrArg tri v
  rw [tri_mul,tri_mul,tri_mul,hu₀,hr₀,tri_pos a,one_mul] at z
  have m := tri_sq (sub_ne_zero.mpr (show t ≠ x from neq))
  apply mul_left_cancel₀ (tri_ne (sub_ne_zero.mpr (show t ≠ x from neq)))
  rw [pair,← mul_assoc,mul_comm (tri (t-x)),mul_assoc,z,← mul_assoc,tri_sq ht,one_mul]
  rw [mul_left_comm,m,mul_one]

theorem chain_root (hp : p ≠ 0)
    (h : Chain p (derivative p*r) f) (hx : p.eval x = 0) :
    Quiet x (fun t => f t - tri (r.eval x) * tri (t-x)) := by
  by_cases e : r.eval x = 0
  · simpa only [e,tri_zero,zero_mul,sub_zero] using (h x).1 (root_regular hp hx e)
  obtain ⟨m,v⟩ := root_pole hp hx e
  refine quiet_congr ((h x).2 m) ?_
  filter_upwards [v] with t ht using congrArg (f t - ·) ht

end

noncomputable section

variable {p q r : ℝ[X]} {x a b : ℝ} {f : ℝ → ℤ} {S : Finset ℝ}

def tails (S : Finset ℝ) (r : ℝ[X]) (t : ℝ) :=
  ∑ z ∈ S, tri (r.eval z) * tri (t-z)

theorem tails_off (hx : x ∉ S) (r : ℝ[X]) : Quiet x (tails S r) := by
  refine ⟨tails S r x,?_⟩
  have h : ∀ᶠ t in 𝓝 x, ∀ z ∈ S, tri (t-z) = tri (x-z) := by
    refine (Finset.eventually_all _).mpr ?_
    intro z hz
    exact same_sign (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (show x ≠ z from fun e => hx (e.symm ▸ hz)))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
  exact Finset.sum_congr rfl fun z hz => congrArg (tri (r.eval z) * ·) (ht z hz)

theorem chain_shift (h : Chain p (derivative p*r) f) :
    ∃ k, ∀ x : ℝ, ∀ᶠ t in 𝓝[≠] x, f t - tails p.roots.toFinset r t = k := by
  apply quiet_global
  intro x
  by_cases hp : p = 0
  · subst p
    have e : Multiple x (derivative (0:ℝ[X])*r) 0 :=
      ⟨fun _ => 0,continuousAt_const,Eventually.of_forall fun _ => by simp⟩
    simpa [tails] using (h x).1 e
  by_cases hx : p.eval x = 0
  · have a : x ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx)
    have g := tails_off (show x ∉ p.roots.toFinset.erase x by simp) r
    refine quiet_congr (quiet_sub (chain_root hp h hx) g) (Eventually.of_forall fun t => ?_)
    unfold tails
    rw [← Finset.add_sum_erase _ _ a,sub_add_eq_sub_sub]
  have e : x ∉ p.roots.toFinset := fun hx' =>
    hx ((mem_roots hp).mp (Multiset.mem_toFinset.mp hx'))
  exact quiet_sub ((h x).1 (regular _ hx)) (tails_off e _)

theorem tails_right (S : Finset ℝ) (r : ℝ[X]) (x : ℝ) :
    ∀ᶠ t in 𝓝[>] x, tails S r t = ∑ z ∈ S, tri (r.eval z) * (if x < z then -1 else 1) := by
  have h : ∀ᶠ t in 𝓝[>] x, ∀ z ∈ S, tri (t-z) = if x < z then -1 else 1 := by
    refine (Finset.eventually_all _).mpr fun z _ => ?_
    split
    next e =>
      filter_upwards [Ioo_mem_nhdsGT e] with t ht using tri_neg (sub_neg.mpr ht.2)
    next e =>
      filter_upwards [self_mem_nhdsWithin] with t ht using
        tri_pos (sub_pos.mpr ((le_of_not_gt e).trans_lt ht))
  filter_upwards [h] with t ht
  exact Finset.sum_congr rfl fun z hz => congrArg (tri (r.eval z) * ·) (ht z hz)

theorem tails_left (S : Finset ℝ) (r : ℝ[X]) (x : ℝ) :
    ∀ᶠ t in 𝓝[<] x, tails S r t = ∑ z ∈ S, tri (r.eval z) * (if z < x then 1 else -1) := by
  have h : ∀ᶠ t in 𝓝[<] x, ∀ z ∈ S, tri (t-z) = if z < x then 1 else -1 := by
    refine (Finset.eventually_all _).mpr fun z _ => ?_
    split
    next e =>
      filter_upwards [Ioo_mem_nhdsLT e] with t ht using tri_pos (sub_pos.mpr ht.1)
    next e =>
      filter_upwards [self_mem_nhdsWithin] with t ht using
        tri_neg (sub_neg.mpr (lt_of_lt_of_le ht (le_of_not_gt e)))
  filter_upwards [h] with t ht
  exact Finset.sum_congr rfl fun z hz => congrArg (tri (r.eval z) * ·) (ht z hz)

/-- Difference of the products of neighbouring signs at the two
interior limits. Every distinct open-interval root contributes twice
its query sign, independently of its multiplicity. -/
theorem query_sum (h : Chain p (derivative p*r) f) (hab : a < b)
    {A B : ℤ} (ha : ∀ᶠ t in 𝓝[>] a, f t = A) (hb : ∀ᶠ t in 𝓝[<] b, f t = B) :
    B-A = 2 * ∑ z ∈ p.roots.toFinset.filter (fun z => a < z ∧ z < b), tri (r.eval z) := by
  obtain ⟨k,hk⟩ := chain_shift h
  obtain ⟨u,g,p₁,p₂⟩ := (ha.and (((hk a).filter_mono (nhdsGT_le_nhdsNE a)).and
    (tails_right p.roots.toFinset r a))).exists
  obtain ⟨v,j,q₁,q₂⟩ := (hb.and (((hk b).filter_mono (nhdsLT_le_nhdsNE b)).and
    (tails_left p.roots.toFinset r b))).exists
  rw [g,p₂] at p₁
  rw [j,q₂] at q₁
  rw [sub_eq_iff_eq_add.mp p₁,sub_eq_iff_eq_add.mp q₁,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h₀ : a < z
  · by_cases h₁ : z < b <;> simp [h₀,h₁]
    ring
  have h₁ := lt_of_le_of_lt (le_of_not_gt h₀) hab
  simp [h₀,h₁]

end

end Kasumi.Onset.Power.Decision

#print axioms Kasumi.Onset.Power.Decision.tri_neg
#print axioms Kasumi.Onset.Power.Decision.tri_zero
#print axioms Kasumi.Onset.Power.Decision.tri_pos
#print axioms Kasumi.Onset.Power.Decision.tri_mul
#print axioms Kasumi.Onset.Power.Decision.tri_sq
#print axioms Kasumi.Onset.Power.Decision.tri_ne
#print axioms Kasumi.Onset.Power.Decision.same_sign
#print axioms Kasumi.Onset.Power.Decision.poly_cont
#print axioms Kasumi.Onset.Power.Decision.punctured
#print axioms Kasumi.Onset.Power.Decision.quiet_add
#print axioms Kasumi.Onset.Power.Decision.quiet_sub
#print axioms Kasumi.Onset.Power.Decision.quiet_congr
#print axioms Kasumi.Onset.Power.Decision.quiet_global
#print axioms Kasumi.Onset.Power.Decision.last_chain
#print axioms Kasumi.Onset.Power.Decision.inverse_factor
#print axioms Kasumi.Onset.Power.Decision.normal_pair
#print axioms Kasumi.Onset.Power.Decision.reverse_step
#print axioms Kasumi.Onset.Power.Decision.vanishing_step
#print axioms Kasumi.Onset.Power.Decision.next_chain
#print axioms Kasumi.Onset.Power.Decision.regular
#print axioms Kasumi.Onset.Power.Decision.factor_identity
#print axioms Kasumi.Onset.Power.Decision.log_factor
#print axioms Kasumi.Onset.Power.Decision.root_regular
#print axioms Kasumi.Onset.Power.Decision.root_pole
#print axioms Kasumi.Onset.Power.Decision.chain_root
#print axioms Kasumi.Onset.Power.Decision.tails_off
#print axioms Kasumi.Onset.Power.Decision.chain_shift
#print axioms Kasumi.Onset.Power.Decision.tails_right
#print axioms Kasumi.Onset.Power.Decision.tails_left
#print axioms Kasumi.Onset.Power.Decision.query_sum
