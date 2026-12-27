import FiveTerms
import Mathlib.Analysis.ODE.Gronwall

/-! Residual enclosures for continuous slabs and backward Euler increments.
All stability constants act on the chosen conservative coordinates. -/
noncomputable section
namespace Kasumi.DefectTube
open Finset Real Set
variable {J X : Type*} [Fintype J]

def len (q : J → ℝ) := √(∑ j, q j ^ 2)
def pair (q r : J → ℝ) := ∑ j, q j * r j

theorem len_nonneg (q : J → ℝ) : 0 ≤ len q := sqrt_nonneg _

theorem square (q : J → ℝ) : len q ^ 2 = ∑ j, q j ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem cauchy (q r : J → ℝ) : pair q r ≤ len q * len r :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem len_self (q : J → ℝ) : len (q-q) = 0 := by
  simp [len]

def stable (Q : X → J → ℝ) (F : ℝ → X → J → ℝ)
    (D : X → Prop) (t μ : ℝ) : Prop :=
  ∀ q r, D q → D r → pair (Q q-Q r) (F t q-F t r) ≤ μ * len (Q q-Q r)^2

def defect (Q : X → J → ℝ) (F : ℝ → X → J → ℝ) (t h : ℝ) (u v : X) :=
  Q v - Q u - h • F t v

omit [Fintype J] in
theorem grow_pos {r ρ x : ℝ} (hr : 0 < r) (he : 0 < ρ) (μ : ℝ) (hx : 0 ≤ x) :
    0 < gronwallBound r μ ρ x := by
  rcases lt_trichotomy μ 0 with hn|hn|hp
  · rw [gronwallBound_of_K_ne_0 hn.ne]
    exact add_pos_of_pos_of_nonneg (mul_pos hr (exp_pos _))
      (mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos he.le hn.le)
        (sub_nonpos.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hn.le hx))))
  · rw [hn,gronwallBound_K0]
    exact add_pos_of_pos_of_nonneg hr (mul_nonneg he.le hx)
  rw [gronwallBound_of_K_ne_0 hp.ne']
  exact add_pos_of_pos_of_nonneg (mul_pos hr (exp_pos _))
    (mul_nonneg (div_nonneg he.le hp.le) (sub_nonneg.mpr (one_le_exp (mul_nonneg hp.le hx))))

theorem energy_derivative {D E : ℝ → J → ℝ} {t : ℝ}
    (h : ∀ j, HasDerivAt (fun s => E s j) (D t j) t) :
    HasDerivAt (fun s => len (E s) ^ 2) (2 * pair (E t) (D t)) t := by
  simp only [square]
  convert HasDerivAt.sum (u:=univ) (fun j _ => (h j).pow 2) using 1
  simp [pair,mul_sum,mul_assoc]

/-- Square the barrier, so the proof does not differentiate a norm
at an exact hit. A positive perturbation goes to zero at the end. -/
theorem continuous_bound {D E : ℝ → J → ℝ} {a b r ρ μ : ℝ} (hab : a ≤ b)
    (hi : len (E a) ≤ r) (hr : 0 ≤ ρ)
    (hd : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => E s j) (D t j) t)
    (hs : ∀ t ∈ Icc a b, pair (E t) (D t) ≤ μ * len (E t)^2 + len (E t)*ρ) :
    len (E b) ≤ gronwallBound r μ ρ (b-a) := by
  have h0 := (len_nonneg _).trans hi
  have hf (x : ℝ) (hx : x ∈ Icc a b) := energy_derivative (D:=D) (E:=E) (hd x hx)
  let H (ε : ℝ) := gronwallBound (r+ε) μ (ρ+ε) (b-a)
  have cont : Continuous H := by
    unfold H
    by_cases hm : μ = 0
    · simp only [hm,gronwallBound_K0]
      fun_prop
    simp only [gronwallBound_of_K_ne_0 hm]
    fun_prop
  have h : len (E b) ≤ H 0 := by
    refine ContinuousWithinAt.closure_le (s:=Ioi (0:ℝ)) (by simp) continuousWithinAt_const
      cont.continuousWithinAt ?_
    intro ε hε
    have ep : 0 < ε := hε
    let B := fun x => gronwallBound (r+ε) μ (ρ+ε) (x-a)
    have pos (x : ℝ) (hx : a ≤ x) : 0 < B x :=
      grow_pos (add_pos_of_nonneg_of_pos h0 ep) (add_pos_of_nonneg_of_pos hr ep)
        μ (sub_nonneg.mpr hx)
    have hB (x : ℝ) : HasDerivAt (fun s => B s ^ 2) (2*B x*(μ*B x+(ρ+ε))) x := by
      simpa [B] using (hasDerivAt_gronwallBound_shift (r+ε) μ (ρ+ε) x a).pow 2
    have hi' : len (E a) ^ 2 ≤ B a ^ 2 := by
      rw [show B a = r+ε by simp [B,gronwallBound_x0]]
      exact pow_le_pow_left₀ (len_nonneg _) (hi.trans (le_add_of_nonneg_right ep.le)) _
    have hsq : len (E b)^2 ≤ B b^2 := by
      refine image_le_of_deriv_right_lt_deriv_boundary
        (f:=fun x => len (E x)^2) (f':=fun x => 2*pair (E x) (D x))
        (a:=a) (b:=b) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hf x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
        hi' hB ?_ (right_mem_Icc.mpr hab)
      intro x hx he
      have hpos := pos x hx.1
      have hlen : len (E x) = B x := by
        simpa only [sqrt_sq (len_nonneg _),sqrt_sq hpos.le] using congrArg Real.sqrt he
      have hl := hs x ⟨hx.1,hx.2.le⟩
      rw [hlen] at hl
      calc
        _ ≤ 2*(μ*B x ^ 2 + B x*ρ) := mul_le_mul_of_nonneg_left hl (by norm_num)
        _ < 2*(μ*B x ^ 2 + B x*ρ) + 2*(B x*ε) := lt_add_of_pos_right _ (by positivity)
        _ = 2 * B x * (μ * B x + (ρ + ε)) := by ring
    simpa only [sqrt_sq (len_nonneg _),sqrt_sq (pos b hab).le] using sqrt_le_sqrt hsq
  simpa only [H,add_zero] using h

variable {Q : X → J → ℝ} {F : ℝ → X → J → ℝ} {D : X → Prop}

theorem slab {q p : ℝ → X} {P : ℝ → J → ℝ} {a b r ρ μ : ℝ}
    (hab : a ≤ b) (hi : len (Q (q a) - Q (p a)) ≤ r) (hr : 0 ≤ ρ)
    (hq : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => Q (q s) j) (F t (q t) j) t)
    (hp : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => Q (p s) j) (P t j) t)
    (hqD : ∀ t ∈ Icc a b, D (q t)) (hpD : ∀ t ∈ Icc a b, D (p t))
    (hs : ∀ t ∈ Icc a b, stable Q F D t μ)
    (hrp : ∀ t ∈ Icc a b, len (F t (p t) - P t) ≤ ρ) :
    len (Q (q b)-Q (p b)) ≤ gronwallBound r μ ρ (b-a) := by
  refine continuous_bound (E:=fun t => Q (q t)-Q (p t))
    (D:=fun t => F t (q t)-P t) hab hi hr
    (fun t ht j => (hq t ht j).sub (hp t ht j)) ?_
  intro t ht
  have he (u v w x : J → ℝ) :
      pair u (v-x) = pair u (v-w) + pair u (w-x) := by
    simp only [pair,Pi.sub_apply,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he _ _ (F t (p t))]
  exact add_le_add (hs t ht (q t) (p t) (hqD _ ht) (hpD _ ht))
    ((cauchy _ _).trans (mul_le_mul_of_nonneg_left (hrp _ ht) (len_nonneg _)))
theorem implicit_bound {t h μ r : ℝ} {x y u v : X}
    (hn : 0 ≤ h) (hd : 0 < 1-h*μ)
    (hi : len (Q x - Q u) ≤ r)
    (hy : D y) (hv : D v)
    (hs : stable Q F D t μ)
    (he : defect Q F t h x y = 0) :
    len (Q y-Q v) ≤ (r + len (defect Q F t h u v))/(1-h*μ) := by
  let e := Q y-Q v
  let d := defect Q F t h u v
  have hdif : e = Q x - Q u + h • (F t y-F t v) + (-d) := by
    have hy' := sub_eq_zero.mp he
    unfold e
    rw [sub_eq_iff_eq_add.mp hy',smul_sub]
    unfold d defect
    abel
  have hb : pair e e = pair e (Q x-Q u) + h * pair e (F t y-F t v) + pair e (-d) := by
    conv_lhs => rhs; rw [hdif]
    simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hsq : pair e e = len e ^ 2 := by rw [square]; simp [pair,pow_two]
  have h0 := (len_nonneg _).trans hi
  have h1 := (cauchy e (Q x-Q u)).trans (mul_le_mul_of_nonneg_left hi (len_nonneg e))
  have h2 : h * pair e (F t y-F t v) ≤ h * (μ * len e^2) :=
    mul_le_mul_of_nonneg_left (hs y v hy hv) hn
  have h3 : pair e (-d) ≤ len e * len d := by
    simpa [len] using cauchy e (-d)
  change len e ≤ (r+len d)/(1-h*μ)
  rw [le_div_iff₀ hd]
  by_cases hpos : len e = 0
  · rw [hpos,zero_mul]
    exact add_nonneg h0 (len_nonneg _)
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (len_nonneg _) (Ne.symm hpos) : 0 < len e)
  linarith only [hb,hsq,h1,h2,h3]
/-- Signed one-sided constants may also be bounded above using a global
Lipschitz estimate, without supplying a logarithmic norm. -/
theorem stable_of_lipschitz {t μ : ℝ}
    (hl : ∀ q r, D q → D r → len (F t q-F t r) ≤ μ * len (Q q-Q r)) :
    stable Q F D t μ := by
  intro q r hq hr
  exact (cauchy _ _).trans ((mul_le_mul_of_nonneg_left (hl q r hq hr)
    (len_nonneg _)).trans_eq (by ring))

theorem component (q : J → ℝ) (j : J) : |q j| ≤ len q := by
  rw [←sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (single_le_sum (f:=fun j => q j^2) (fun _ _ => sq_nonneg _)
    (mem_univ j))

theorem scale (a : ℝ) (u : J → ℝ) : len (a • u) = |a| * len u := by
  simp only [len,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum,
    Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs]

theorem triangle (u v : J → ℝ) : len (u+v) ≤ len u+len v := by
  have he : len (u+v)^2 = len u^2 + 2*pair u v + len v^2 := by
    simp only [square,pair,mul_sum,←sum_add_distrib,Pi.add_apply]
    exact sum_congr rfl fun _ _ => by ring
  have hs : len (u+v)^2 ≤ (len u+len v)^2 := by linarith only [he,cauchy u v]
  simpa only [sqrt_sq (len_nonneg _),sqrt_sq (add_nonneg (len_nonneg _) (len_nonneg _))]
    using sqrt_le_sqrt hs

omit [Fintype J] in
def chord (a h : ℝ) (u v : J → ℝ) (s : ℝ) := u + ((s-a)/h) • (v-u)
omit [Fintype J] in
def slope (h : ℝ) (u v : J → ℝ) := (1/h) • (v-u)

omit [Fintype J] in
theorem chord_deriv (a h : ℝ) (u v : J → ℝ) (s : ℝ) (j : J) :
    HasDerivAt (fun t => chord a h u v t j) (slope h u v j) s :=
  ((((hasDerivAt_id' s).sub_const a).div_const h).mul_const (v j-u j)).const_add (u j)

theorem length {a b s : ℝ} {u v : J → ℝ} (hab : a < b) (hs : s ∈ Icc a b) :
    len (chord a (b-a) u v s-v) ≤ len (v-u) := by
  have h : 0 < b-a := sub_pos.mpr hab
  have hc : chord a (b-a) u v s - v = ((s-a)/(b-a)-1) • (v-u) := by
    unfold chord
    rw [sub_smul,one_smul]
    abel
  have ht : |(s-a)/(b-a)-1| ≤ 1 := by
    have lo := div_nonneg (sub_nonneg.mpr hs.1) h.le
    have hi := (div_le_one h).mpr (sub_le_sub_right hs.2 a)
    rw [abs_le]
    constructor <;> linarith
  rw [hc,scale]
  exact mul_le_of_le_one_left (len_nonneg _) ht

def budget (Q : X → J → ℝ) (F : ℝ → X → J → ℝ) (a b : ℝ)
    (u v : X) (L T : ℝ) :=
  L * len (Q v-Q u) + T*(b-a) + len (defect Q F b (b-a) u v)/(b-a)

/-- A bound using the conservative chord, the time and state moduli,
and the full backward Euler residual of the computed trajectory. -/
theorem chord_upper {a b s L T : ℝ} {u v y : X}
    (hab : a < b) (hs : s ∈ Icc a b)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hy : Q y = chord a (b-a) (Q u) (Q v) s)
    (hl : len (F s y-F b v) ≤ L*len (Q y-Q v)+T*|s-b|) :
    len (F s y - slope (b-a) (Q u) (Q v)) ≤ budget Q F a b u v L T := by
  have h : 0 < b-a := sub_pos.mpr hab
  have hd : F b v - slope (b-a) (Q u) (Q v) =
      (-(1/(b-a))) • defect Q F b (b-a) u v := by
    funext j
    simp only [slope,defect,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    field_simp
    ring
  have ht : |s-b| ≤ b-a := by
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
    linarith only [hs.1]
  have he : len (F b v - slope (b-a) (Q u) (Q v)) =
      len (defect Q F b (b-a) u v)/(b-a) := by
    rw [hd,scale,abs_neg,abs_of_pos (by positivity : 0 < 1/(b-a))]
    ring
  rw [←sub_add_sub_cancel (F s y) (F b v)]
  refine (triangle _ _).trans (add_le_add (hl.trans ?_) he.le)
  rw [hy]
  exact add_le_add (mul_le_mul_of_nonneg_left (length hab hs) hL)
    (mul_le_mul_of_nonneg_left ht hT)
end Kasumi.DefectTube
#print axioms Kasumi.DefectTube.len_nonneg
#print axioms Kasumi.DefectTube.square
#print axioms Kasumi.DefectTube.cauchy
#print axioms Kasumi.DefectTube.len_self
#print axioms Kasumi.DefectTube.grow_pos
#print axioms Kasumi.DefectTube.energy_derivative
#print axioms Kasumi.DefectTube.continuous_bound
#print axioms Kasumi.DefectTube.slab
#print axioms Kasumi.DefectTube.implicit_bound
#print axioms Kasumi.DefectTube.stable_of_lipschitz
#print axioms Kasumi.DefectTube.component
#print axioms Kasumi.DefectTube.scale
#print axioms Kasumi.DefectTube.triangle
#print axioms Kasumi.DefectTube.chord_deriv
#print axioms Kasumi.DefectTube.length
#print axioms Kasumi.DefectTube.chord_upper
