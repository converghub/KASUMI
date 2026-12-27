import BuriedWeakBit

/-! Acquisition takes one Boolean comparison at each of n stages. Decoding only consumes the n returned bits. The real coordinate and threshold arithmetic is exact. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
abbrev Bits (n : ℕ) := Fin n → Bool

def acquire (compare : ℝ → Bool) : (n : ℕ) → ℝ → ℝ → Bits n
  | 0, _, _ => Fin.elim0
  | n+1, l, u =>
    let m := (l+u)/2
    let b := compare m
    Fin.cons (α:=fun _ => Bool) b (acquire compare n (if b then l else m) (if b then m else u))

def centerOf : (n : ℕ) → ℝ → ℝ → Bits n → ℝ
  | 0, l, u, _ => (l+u)/2
  | n+1, l, u, b =>
    let m := (l+u)/2
    centerOf n (if b 0 then l else m) (if b 0 then m else u) (Fin.tail b)

def resolution (n : ℕ) (l u : ℝ) := (u-l)/2/(2:ℝ)^n

theorem halves (n : ℕ) (l u : ℝ) :
    resolution n l ((l+u)/2) = resolution (n+1) l u ∧
    resolution n ((l+u)/2) u = resolution (n+1) l u := by
  unfold resolution
  rw [pow_succ]
  constructor <;> ring

theorem safe_search (compare : ℝ → Bool) (n : ℕ) {p l u : ℝ}
    (hp : p ∈ Icc l u)
    (h : ∀ q ∈ Icc l u, q ≠ p → compare q = decide (p ≤ q)) :
    let v := centerOf n l u (acquire compare n l u)
    v ∈ Icc l u ∧ |v-p| ≤ resolution n l u := by
  induction n generalizing l u with
  | zero =>
    simp only [centerOf,resolution,pow_zero,div_one,mem_Icc,abs_le]
    constructor <;> constructor <;> linarith only [hp.1,hp.2]
  | succ n ih =>
    let m := (l+u)/2
    have hm : m ∈ Icc l u := by unfold m; constructor <;> linarith only [hp.1,hp.2]
    by_cases hc : compare m = true
    · have he : p ≤ m := by
        by_contra hn
        have hc' := h m hm (lt_of_not_ge hn).ne
        rw [hc,decide_eq_false hn] at hc'
        contradiction
      have hs := ih (l:=l) (u:=m) ⟨hp.1,he⟩ (fun q hq => h q ⟨hq.1,hq.2.trans hm.2⟩)
      change compare ((l+u)/2) = true at hc
      simp only [acquire,centerOf,hc,Fin.cons_zero,Fin.tail_cons,if_true]
      exact ⟨⟨hs.1.1,hs.1.2.trans hm.2⟩,hs.2.trans_eq (halves n l u).1⟩
    have he : m ≤ p := by
      by_contra hn
      have hc' := h m hm (lt_of_not_ge hn).ne'
      exact hc (hc'.trans (decide_eq_true (lt_of_not_ge hn).le))
    have hc : compare m = false := by simpa using hc
    have hs := ih (l:=m) (u:=u) ⟨he,hp.2⟩
      (fun q hq => h q ⟨hm.1.trans hq.1,hq.2⟩)
    change compare ((l+u)/2) = false at hc
    simp only [acquire,centerOf,hc,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,if_false]
    exact ⟨⟨hm.1.trans hs.1.1,hs.1.2⟩,hs.2.trans_eq (halves n l u).2⟩

theorem binary_search (compare : ℝ → Bool) (n : ℕ) {p l u : ℝ}
    (hp : p ∈ Icc l u)
    (h : ∀ q ∈ Icc l u, compare q = decide (p ≤ q)) :
    let v := centerOf n l u (acquire compare n l u)
    v ∈ Icc l u ∧ |v-p| ≤ resolution n l u :=
  safe_search compare n hp (fun q hq _ => h q hq)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.halves
#print axioms Kasumi.BuriedWeak.safe_search
#print axioms Kasumi.BuriedWeak.binary_search
