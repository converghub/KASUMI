import BalancedPenalty

/-! Minimization under the common mean and signed moment constraints eliminates all unused critical points. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

def Increasing (N : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∀ {a : Range} {S T : Train a}, Pair N S T → 0<orientation S T N →
    ∀ q, Free S q → Free T q → 0<force S q f+force T q g

def Nondecreasing (N : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∀ {a : Range} {S T : Train a}, Pair N S T → 0<orientation S T N →
    ∀ q, Free S q → Free T q → 0≤force S q f+force T q g

theorem penalized (hi : Increasing N f g) (a : Range) {k : ℝ} (hk : 0<k) :
    Increasing N (raise f (reaction a) k) (raise g (reaction a) k) := by
  intro b A B hp ho q hs ht
  rw [force_raise,force_raise]
  linarith only [hi hp ho q hs ht,mul_nonneg hk.le (positive hs (reaction_mono a)),
    mul_nonneg hk.le (positive ht (reaction_mono a))]

theorem reposition (hn : 2≤N) (hp : Pair N S T) (ho : 0<orientation S T N)
    (hf : Regular F f) (hg : Regular G g) (hi : Increasing N f g) :
    ∃ A B : Train (ambient a), Pair N A B ∧
      orientation A B N=orientation S T N ∧ mean A=mean S ∧
      (allNodes A B).card≤N+1 ∧ energy A B F G≤energy S T F G := by
  let Bx := locked (ambient a) N (orientation S T N) (mean S)
  let W := wall a
  let U := rebase S (ambient a) (inset a).1 (inset a).2
  let V := rebase T (ambient a) (inset a).1 (inset a).2
  have hq : Pair N U V := widen hp (inset a).1 (inset a).2
  obtain ⟨x,hx,hx'⟩ := as_coordinates U V hq.left hq.right
  have hx₀ : x ∈ Bx := (locked_iff (by omega) hx hx').mpr ⟨hq,rfl,rfl⟩
  have hw : combined W W x=0 := by
    rw [measured hx hx',energy]
    rw [show testSum V.points W=0 from harmless T,add_zero]
    exact harmless S
  have hb : IsCompact Bx := compact_locked ..
  obtain ⟨z,_,hz⟩ := hb.exists_isMinOn ⟨x,hx₀⟩
    (both_cont (regular_cont hf) (regular_cont hg)).continuousOn
  obtain ⟨k,hk,ht⟩ := obtain_weight (C:=combined F G x) (L:=combined F G z) a
  have hu := raise_regular hf (wall_regular a) k
  have hv := raise_regular hg (wall_regular a) k
  obtain ⟨y,hy,hy'⟩ := hb.exists_isMinOn ⟨x,hx₀⟩
    (both_cont (regular_cont hu) (regular_cont hv)).continuousOn
  have hle : combined (raise F (wall a) k) (raise G (wall a) k) y≤
      combined (raise F (wall a) k) (raise G (wall a) k) x := hy' hx₀
  rw [combined_raise,combined_raise,show combined (wall a) (wall a) x=0 from hw,mul_zero,add_zero] at hle
  have hys : Inside (ambient a) y := by
    apply boundary hy.1.1.1
    apply lt_of_mul_lt_mul_left _ hk.le
    have hl : combined F G z≤combined F G y := hz hy
    linarith only [ht,hl,hle]
  let A := from_row y hy.1.1 true
  let B := from_row y hy.1.1 false
  obtain ⟨hp',he,hm⟩ := (locked_iff (S:=A) (T:=B) (by omega) rfl rfl).mp hy
  refine ⟨A,B,hp',he,hm,locked_small hy hn rfl rfl hu hv hys hy'
    (penalized hi a hk hp' (he.symm ▸ ho)),?_⟩
  have he' : combined F G y ≤ combined F G x :=
    (le_add_of_nonneg_right (mul_nonneg hk.le (wall_sum a y))).trans hle
  rw [measured (S:=A) (T:=B) rfl rfl,measured hx hx'] at he'
  exact he'

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.penalized
#print axioms Kasumi.Buried.Moment.Balanced.reposition
