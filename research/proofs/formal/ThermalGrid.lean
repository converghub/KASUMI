import ThermalData
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! Sharp extrapolation at an arbitrary time from irregular exact samples
on a rate grid with two more modes than samples. The same pair of
probabilities attains the diameter at every target time. -/
noncomputable section
namespace Kasumi.Thermal.Grid
open Finset PhaseAffine Polynomial

variable {m n : ℕ}

def rates (m : ℕ) (a h : ℝ) (i : Fin (m+2)) : ℝ := a + (i.val : ℝ)*h

def radius (a h : ℝ) (t : Fin m → ℝ) (T : ℝ) : ℝ :=
  Real.exp (-2*a*T)*(1-Real.exp (-2*h*T))/2 *
    ∏ j, |(Real.exp (-2*h*t j)-Real.exp (-2*h*T))/(1+Real.exp (-2*h*t j))|

def poly (p : Fin n → ℝ) : ℝ[X] := ∑ i, C (p i) * X ^ i.val

theorem evaluate (p : Fin n → ℝ) (x : ℝ) :
    eval x (poly p) = ∑ i, p i * x ^ i.val := by
  simp [poly,eval_finset_sum]

theorem degree_le (p : Fin (m+2) → ℝ) : (poly p).natDegree ≤ m + 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

theorem one {p : Fin n → ℝ} (hp : Prob p) : eval 1 (poly p) = 1 := by
  simp [evaluate,hp.2]

theorem neg_one {p : Fin n → ℝ} (hp : Prob p) : |eval (-1) (poly p)| ≤ 1 := by
  rw [evaluate]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simpa [abs_mul,abs_pow,abs_of_nonneg (hp.1 _)] using hp.2

def step (u : ℝ) (p q : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  (u*Fin.snoc (α:=fun _ => ℝ) p 0 i + Fin.cons (α:=fun _ => ℝ) 0 q i)/(1+u)

theorem step_eval (u : ℝ) (p q : Fin n → ℝ) (x : ℝ) :
    eval x (poly (step u p q)) = (u*eval x (poly p) + x*eval x (poly q))/(1+u) := by
  have h₁ : (∑ i : Fin (n+1), Fin.snoc (α:=fun _ => ℝ) p 0 i * x ^ i.val) =
      ∑ i, p i * x ^ i.val := by
    rw [Fin.sum_univ_castSucc]
    simp
  have h₂ : (∑ i : Fin (n+1), Fin.cons (α:=fun _ => ℝ) 0 q i * x ^ i.val) =
      x * ∑ i, q i * x ^ i.val := by
    rw [Fin.sum_univ_succ]
    simp [pow_succ,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [evaluate,step,div_eq_mul_inv,mul_right_comm _ (1+u)⁻¹,←sum_mul,
    add_mul,sum_add_distrib,mul_assoc u,←mul_sum,h₁,h₂]

theorem step_prob {u : ℝ} {p q : Fin n → ℝ} (hu : 0 < u) (hp : Prob p) (hq : Prob q) :
    Prob (step u p q) := by
  constructor
  · intro i
    have h₁ : 0 ≤ Fin.snoc (α:=fun _ => ℝ) p 0 i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simpa using hp.1 j
    have h₂ : 0 ≤ Fin.cons (α:=fun _ => ℝ) 0 q i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hq.1 j
    exact div_nonneg (add_nonneg (mul_nonneg hu.le h₁) h₂) (by positivity)
  · have h := step_eval u p q 1
    rw [one hp,one hq,mul_one,one_mul,add_comm u,div_self (by positivity)] at h
    simpa [evaluate] using h

def form (x : Fin m → ℝ) (s : ℝ) := (1-s) * ∏ j, ((x j-s)/(1+x j))

theorem endpoints (x : Fin m → ℝ) (hx : ∀ j, 0 < x j) :
    ∃ p q : Fin (m+2) → ℝ, Prob p ∧ Prob q ∧
      ∀ s, eval s (poly p) - eval s (poly q) = form x s := by
  induction m with
  | zero =>
    refine ⟨![1,0],![0,1],?_,?_,?_⟩
    · exact ⟨by intro i; fin_cases i <;> norm_num, by rw [Fin.sum_univ_succ,Fin.sum_univ_succ]; norm_num⟩
    · exact ⟨by intro i; fin_cases i <;> norm_num, by rw [Fin.sum_univ_succ,Fin.sum_univ_succ]; norm_num⟩
    · intro s
      simp [evaluate,Fin.sum_univ_two,form]
  | succ m ih =>
    obtain ⟨p,q,hp,hq,he⟩ := ih (fun j => x j.succ) (fun j => hx _)
    refine ⟨step (x 0) p q,step (x 0) q p,step_prob (hx _) hp hq,step_prob (hx _) hq hp,?_⟩
    intro s
    rw [step_eval,step_eval]
    calc
      _ = ((x 0-s)/(1+x 0)) * (eval s (poly p) - eval s (poly q)) := by ring
      _ = form x s := by rw [he,form,form,Fin.prod_univ_succ]; ring

theorem form_neg_one {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) : form x (-1) = 2 := by
  have hp (j : Fin m) : (x j - -1)/(1+x j) = 1 := by
    rw [sub_neg_eq_add,add_comm,div_self (by have := hx j; positivity)]
  simp only [form,hp]
  norm_num

theorem form_root (x : Fin m → ℝ) (j : Fin m) : form x (x j) = 0 := by
  rw [form,prod_eq_zero (mem_univ j) (by simp),mul_zero]

def nodes (x : Fin m → ℝ) : Option (Option (Fin m)) → ℝ
  | none => -1
  | some none => 1
  | some (some j) => x j

theorem distinct {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) (hu : ∀ j, x j < 1)
    (hd : Function.Injective x) : Function.Injective (nodes x) := by
  rintro (_|_|j) (_|_|k) h <;> simp [nodes] at h ⊢
  · norm_num at h
  · linarith [hx k]
  · norm_num at h
  · linarith [hu k]
  · linarith [hx j]
  · linarith [hu j]
  · exact hd h

theorem interpolation {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) (hu : ∀ j, x j < 1)
    (hd : Function.Injective x) {p q : Fin (m+2) → ℝ} (hp : Prob p) (hq : Prob q)
    (he : ∀ j, eval (x j) (poly p) = eval (x j) (poly q)) (s : ℝ) :
    2 * (eval s (poly p) - eval s (poly q)) =
      (eval (-1) (poly p) - eval (-1) (poly q)) * form x s := by
  obtain ⟨p',q',hp',hq',hdiff⟩ := endpoints x hx
  let H := C (2 : ℝ)*(poly p - poly q) -
    C (eval (-1) (poly p) - eval (-1) (poly q))*(poly p' - poly q')
  have value (w : ℝ) : eval w H = 2 * (eval w (poly p) - eval w (poly q)) -
      (eval (-1) (poly p) - eval (-1) (poly q)) * form x w := by
    simp only [H,eval_sub,eval_mul,eval_C,hdiff]
  have hn : H.natDegree ≤ m + 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans
        ((natDegree_sub_le _ _).trans (max_le (degree_le _) (degree_le _)))
    · exact (natDegree_C_mul_le _ _).trans
        ((natDegree_sub_le _ _).trans (max_le (degree_le _) (degree_le _)))
  have h0 : H = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero H (distinct hx hu hd) ?_ ?_
    · rintro (_|_|j) <;> rw [value]
      · simp only [nodes,form_neg_one hx]
        ring
      · simp [nodes,one hp,one hq,form]
      · simp [nodes,he,form_root]
    · simpa using Nat.lt_succ_of_le hn
  exact sub_eq_zero.mp ((value s).symm.trans (by rw [h0,eval_zero]))

theorem diameter {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) (hu : ∀ j, x j < 1)
    (hd : Function.Injective x) {p q : Fin (m+2) → ℝ} (hp : Prob p) (hq : Prob q)
    (he : ∀ j, eval (x j) (poly p) = eval (x j) (poly q)) (s : ℝ) :
    |eval s (poly p) - eval s (poly q)| ≤ |form x s| := by
  have hc : |eval (-1) (poly p) - eval (-1) (poly q)| ≤ 2 := by
    exact (abs_sub _ _).trans (by linarith [neg_one hp,neg_one hq])
  have hv := congrArg abs (interpolation hx hu hd hp hq he s)
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_mul] at hv
  exact le_of_mul_le_mul_left (hv.trans_le (mul_le_mul_of_nonneg_right hc (abs_nonneg _)))
    (by norm_num : (0 : ℝ) < 2)

def arg (h t : ℝ) := Real.exp (-2*h*t)

theorem arg_pos (h t : ℝ) : 0 < arg h t := Real.exp_pos _

theorem arg_lt {h t : ℝ} (hh : 0 < h) (ht : 0 < t) : arg h t < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) hh) ht)

theorem arg_injective {h : ℝ} (hh : 0 < h) : Function.Injective (arg h) := by
  intro u v huv
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hh.ne')
    (Real.exp_eq_exp.mp huv)

theorem transfer (a h t : ℝ) {p : Fin (m+2) → ℝ} (hp : Prob p) :
    dot p (fun i => response (rates m a h i) t) =
      1 - arg a t * eval (arg h t) (poly p) := by
  have e (i : Fin (m+2)) : Real.exp (-2 * rates m a h i * t) =
      arg a t * arg h t ^ i.val := by
    rw [arg,arg,←Real.exp_nat_mul,←Real.exp_add,rates]
    congr 1
    ring
  simp only [dot,response,e,mul_sub,mul_one,sum_sub_distrib,hp.2,evaluate,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem distance (a h T : ℝ) {p q : Fin (m+2) → ℝ} (hp : Prob p) (hq : Prob q) :
    |dot p (fun i => response (rates m a h i) T) - dot q (fun i => response (rates m a h i) T)| =
      arg a T * |eval (arg h T) (poly p) - eval (arg h T) (poly q)| := by
  rw [transfer _ _ _ hp,transfer _ _ _ hq,sub_sub_sub_cancel_left,
    ←mul_sub,abs_mul,abs_of_pos (arg_pos a T),abs_sub_comm]

theorem width (a : ℝ) {h : ℝ} (hh : 0 < h) (t : Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    arg a T * |form (fun j => arg h (t j)) (arg h T)| = 2 * radius a h t T := by
  have hv : 0 ≤ 1 - arg h T := sub_nonneg.mpr (by
    rcases hT.eq_or_lt with rfl | h'
    · simp [arg]
    · exact (arg_lt hh h').le)
  rw [form,abs_mul,abs_of_nonneg hv,abs_prod]
  unfold arg radius
  ring

theorem radius_nonneg (a : ℝ) {h : ℝ} (hh : 0 < h) (t : Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ radius a h t T := by
  have h0 := mul_nonneg (arg_pos a T).le (abs_nonneg (form (fun j => arg h (t j)) (arg h T)))
  rw [width a hh t hT] at h0
  linarith

theorem radius_pos (a : ℝ) {h : ℝ} (hh : 0 < h) {t : Fin m → ℝ} {T : ℝ} (hT : 0 < T)
    (hn : ∀ j, t j ≠ T) : 0 < radius a h t T := by
  refine mul_pos (div_pos (mul_pos (arg_pos a T) (sub_pos.mpr (arg_lt hh hT))) (by norm_num))
    (prod_pos fun j _ => abs_pos.mpr (div_ne_zero ?_ ?_))
  · exact sub_ne_zero.mpr ((arg_injective hh).ne (hn j))
  · exact (add_pos one_pos (arg_pos h (t j))).ne'

theorem witnesses (a : ℝ) {h : ℝ} (hh : 0 < h) (t : Fin m → ℝ) :
    ∃ p q : Fin (m+2) → ℝ, Prob p ∧ Prob q ∧
      (∀ j, signal (rates m a h) p (t j) = signal (rates m a h) q (t j)) ∧
      ∀ T, 0 ≤ T → |signal (rates m a h) p T - signal (rates m a h) q T| = 2 * radius a h t T := by
  obtain ⟨p,q,hp,hq,he⟩ := endpoints (fun j => arg h (t j)) (fun j => arg_pos _ _)
  refine ⟨p,q,hp,hq,fun j => ?_,fun T hT => ?_⟩
  · have e := he (arg h (t j))
    rw [form_root] at e
    rw [signal,signal,transfer _ _ _ hp,transfer _ _ _ hq,sub_eq_zero.mp e]
  · rw [signal,signal,distance _ _ _ hp hq,he,width a hh t hT]

theorem sharp {a h : ℝ} {t : Fin m → ℝ} {T : ℝ} (_ha : 0 < a) (hh : 0 < h)
    (ht : ∀ j, 0 < t j) (hd : Function.Injective t) (hT : 0 ≤ T) (r : ℝ) :
    PairBound (fun j i => response (rates m a h i) (t j)) 0
      (fun i => response (rates m a h i) T) r ↔ radius a h t T ≤ r := by
  -- The algebraic radius is even valid for real offsets outside the physical range.
  constructor
  · intro hb
    obtain ⟨p,q,hp,hq,he,hw⟩ := witnesses a hh t
    have hr := hb p q hp hq (fun j => by
      change |signal (rates m a h) p (t j) - signal (rates m a h) q (t j)| ≤ 2 * 0
      rw [he j,sub_self,abs_zero,mul_zero])
    exact le_of_mul_le_mul_left ((hw T hT).symm.trans_le hr) (by norm_num : (0 : ℝ) < 2)
  · intro hr p q hp hq hb
    have he (j : Fin m) : eval (arg h (t j)) (poly p) = eval (arg h (t j)) (poly q) := by
      have hj := hb j
      simp only [see,Pi.zero_apply,mul_zero,distance _ _ _ hp hq] at hj
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right hj (arg_pos a (t j))) (abs_nonneg _)))
    rw [distance _ _ _ hp hq]
    have hu := diameter (x:=fun j => arg h (t j)) (fun j => arg_pos _ _)
      (fun j => arg_lt hh (ht j)) ((arg_injective hh).comp hd) hp hq he (arg h T)
    exact (mul_le_mul_of_nonneg_left hu (arg_pos a T).le).trans
      ((width a hh t hT).trans_le (mul_le_mul_of_nonneg_left hr (by norm_num)))

end Kasumi.Thermal.Grid
#print axioms Kasumi.Thermal.Grid.evaluate
#print axioms Kasumi.Thermal.Grid.degree_le
#print axioms Kasumi.Thermal.Grid.one
#print axioms Kasumi.Thermal.Grid.neg_one
#print axioms Kasumi.Thermal.Grid.step_eval
#print axioms Kasumi.Thermal.Grid.step_prob
#print axioms Kasumi.Thermal.Grid.endpoints
#print axioms Kasumi.Thermal.Grid.form_neg_one
#print axioms Kasumi.Thermal.Grid.form_root
#print axioms Kasumi.Thermal.Grid.distinct
#print axioms Kasumi.Thermal.Grid.interpolation
#print axioms Kasumi.Thermal.Grid.diameter
#print axioms Kasumi.Thermal.Grid.arg_pos
#print axioms Kasumi.Thermal.Grid.arg_lt
#print axioms Kasumi.Thermal.Grid.arg_injective
#print axioms Kasumi.Thermal.Grid.transfer
#print axioms Kasumi.Thermal.Grid.distance
#print axioms Kasumi.Thermal.Grid.width
#print axioms Kasumi.Thermal.Grid.radius_nonneg
#print axioms Kasumi.Thermal.Grid.radius_pos
#print axioms Kasumi.Thermal.Grid.witnesses
#print axioms Kasumi.Thermal.Grid.sharp
