import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Logic.Function.Iterate

/-! Rectangular tent filters on any pair of permutations. Neither
period lengths nor commutation are needed for the support and total. -/
noncomputable section
namespace Kasumi.Smooth
open Finset
variable {I : Type}

def energy [Fintype I] (f : I → ℝ) : ℝ := ∑ i, (f i)^2

def box (P : Equiv.Perm I) (s : ℕ) (f : I → ℝ) (i : I) : ℝ :=
  (∑ j ∈ range s, f ((P : I → I)^[j] i)) / s

def tent (P Q : Equiv.Perm I) (s : ℕ) (f : I → ℝ) :=
  box P s (box P s (box Q s (box Q s f)))

theorem tent_support_exact [DecidableEq I] (P Q : Equiv.Perm I) (s : ℕ) (i : I) :
    ∃ S : Finset I, S.card ≤ (2*s-1)^2 ∧
      ∀ f g, (∀ v ∈ S, f v = g v) → tent P Q s f i = tent P Q s g i := by
  let R := range (2*s-1)
  let site (u : ℕ × ℕ) := (Q : I → I)^[u.2] ((P : I → I)^[u.1] i)
  refine ⟨(R ×ˢ R).image site,card_image_le.trans ?_,?_⟩
  · rw [card_product,show R.card = 2*s-1 from card_range _,sq]
  intro f g h
  unfold tent
  have step (T : Equiv.Perm I) (x : I) (a b : I → ℝ)
      (e : ∀ j ∈ range s, a ((T : I → I)^[j] x) = b ((T : I → I)^[j] x)) :
      box T s a x = box T s b x := congrArg (· / (s:ℝ)) (sum_congr rfl e)
  refine step _ _ _ _ fun a ha => step _ _ _ _ fun b hb =>
    step _ _ _ _ fun c hc => step _ _ _ _ fun d hd => h _ ?_
  simp only [mem_range] at ha hb hc hd
  refine mem_image.mpr ⟨(b+a,d+c),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
  simp only [site,Function.iterate_add_apply]

theorem tent_support [DecidableEq I] (P Q : Equiv.Perm I) (s : ℕ) (i : I) :
    ∃ S : Finset I, S.card ≤ 4*s^2 ∧
      ∀ f g, (∀ v ∈ S, f v = g v) → tent P Q s f i = tent P Q s g i := by
  obtain ⟨S,hS,he⟩ := tent_support_exact P Q s i
  refine ⟨S,hS.trans ?_,he⟩
  rw [show 4*s^2 = (2*s)^2 by ring]
  exact Nat.pow_le_pow_left (Nat.sub_le _ _) _

variable [Fintype I]

theorem sum_shift (P : Equiv.Perm I) (s : ℕ) (f : I → ℝ) :
    (∑ i, f ((P : I → I)^[s] i)) = ∑ i, f i :=
  (Equiv.ofBijective _ (P.bijective.iterate s)).sum_comp f

theorem box_total (P : Equiv.Perm I) {s : ℕ} (hs : 0 < s) (f : I → ℝ) :
    (∑ i, box P s f i) = ∑ i, f i := by
  have h : (s:ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  unfold box
  rw [← sum_div,sum_comm]
  simp_rw [sum_shift]
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ h]

theorem tent_total (P Q : Equiv.Perm I) {s : ℕ} (hs : 0 < s) (f : I → ℝ) :
    (∑ i, tent P Q s f i) = ∑ i, f i := by
  rw [tent,box_total _ hs,box_total _ hs,box_total _ hs,box_total _ hs]

end Kasumi.Smooth

#print axioms Kasumi.Smooth.tent_support
#print axioms Kasumi.Smooth.tent_total
