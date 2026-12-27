import BalancedMajorization

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

theorem exact_only (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hd : orientation S T N=amplitude b N) (hm : mean S=midpoint b)
    (hf : Regular F f) (hg : Regular G g) (hi : Increasing N f g)
    (he : value b N F G=energy S T F G) :
    S.points.Perm (ringTrain b N 0).points ∧ T.points.Perm (ringTrain b N Real.pi).points := by
  let U := rebase S (ambient a) (inset a).1 (inset a).2
  let V := rebase T (ambient a) (inset a).1 (inset a).2
  have hq : Pair N U V := widen hp (inset a).1 (inset a).2
  obtain ⟨x,hx,hx'⟩ := as_coordinates U V hq.left hq.right
  let Bx := locked (ambient a) N (amplitude b N) (midpoint b)
  have hxo : x∈Bx := (locked_iff (by omega) hx hx').mpr ⟨hq,hd,hm⟩
  have hm₀ : IsMinOn (combined F G) Bx x := by
    intro y hy
    let A := from_row y hy.1.1 true
    let B := from_row y hy.1.1 false
    obtain ⟨hp',hd',hm'⟩ := (locked_iff (S:=A) (T:=B) (by omega) rfl rfl).mp hy
    change combined F G x≤combined F G y
    rw [measured hx hx',measured (S:=A) (T:=B) (r:=y) rfl rfl]
    exact he.ge.trans (strict_min hn hp' hb hd' hm' hf hg hi)
  have hxi : Inside (ambient a) x := by
    intro j
    have h := (joint_mem x _).mpr ⟨j,rfl⟩
    rw [hx,hx',List.mem_append] at h
    have hu : Admits a (x j) := h.elim (S.valid _) (T.valid _)
    exact ⟨(sub_lt_self _ (margin_pos a)).trans_le hu.1,
      hu.2.trans_lt (lt_add_of_pos_right _ (margin_pos a))⟩
  have ho := (cosine_mass hb hn).trans_eq hd.symm
  exact narrow hn hp ho (locked_small (S:=U) (T:=V) hxo hn hx hx' hf hg hxi hm₀ (hi (S:=U) (T:=V) hq ho)) hd hm

theorem strict_force (hs : Free S q) (hf : StrictMono f) (hn : 0<S.points.length) :
    0<force S q f := by
  rw [←centered hs f (f q)]
  let d := fun p => (f p-f q)/(p-q)
  have hd (p : ℝ) : 0≤d p := by
    rcases le_total p q with h|h
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hf.monotone h)) (sub_nonpos.mpr h)
    exact div_nonneg (sub_nonneg.mpr (hf.monotone h)) (sub_nonneg.mpr h)
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil S.points (List.ne_nil_of_length_pos hn)
  apply lt_of_lt_of_le _ (single S.points hd hp)
  rcases lt_or_gt_of_ne (hs.avoid p hp) with h|h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (hf h)) (sub_neg.mpr h)
  exact div_pos (sub_pos.mpr (hf h)) (sub_pos.mpr h)

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.exact_only
#print axioms Kasumi.Buried.Moment.Balanced.strict_force
