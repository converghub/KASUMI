import TransferRational

/-! The empty family, exact channels and redundant channels use the same trichotomy. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

variable {o e : ℝ}
variable {F : Subfield ℝ}
variable {q : ι → Channel ℝ}

theorem admissible (h : Valid q) (hn : 2≤N) (hv : Admits a v) :
    v≤point a N q ↔ ∀ i, sense N (q i).degree (q i).shift ((v-a.lo)/4)≤2*(q i).error := by
  rw [point,intervals (channels h a N) hn (e:=errors q) h.error hv]
  refine forall_congr' (fun i => ?_)
  rw [errors,←below (channels h a N i).toResponse hn (h.error i) hv,visibility hn hv]

theorem all_strict [Finite ι] (h : Valid q) (hn : 2≤N) :
    v<point a N q ↔ v<a.hi ∧ ∀ i, v<limit a N (hear a N q i) (errors q i) := by
  constructor
  · intro ht
    exact ⟨ht.trans_le (available h hn a).2,fun i =>
      ht.trans_le (restriction (channels h a N) hn (e:=errors q) h.error i)⟩
  rintro ⟨ht,hs⟩
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    exact ht.trans_le ((admissible h hn (right a)).mpr (isEmptyElim ·))
  | inr hi =>
    obtain ⟨i,he⟩ := champion (channels h a N) hn (e:=errors q) h.error
    exact (hs i).trans_eq he.symm

theorem interior [Finite ι] (h : Valid q) (hn : 2≤N) (hv : Admits a v) :
    v<point a N q ↔ v<a.hi ∧ ∀ i, N≤(q i).degree →
      sense N (q i).degree (q i).shift ((v-a.lo)/4)<2*(q i).error := by
  rw [all_strict (a:=a) (v:=v) h hn]
  apply and_congr_right
  intro ht
  refine forall_congr' (fun i => ?_)
  by_cases hk : N≤(q i).degree
  · rw [←visibility hn hv,hear,errors,strict_cut hn hk (origin h a i) (h.error i) hv ht,
      imp_iff_right hk]
  exact iff_of_true (ht.trans_le (not_lt.mp fun hl => hk
    (relevant hn (origin h a i) (h.error i) hl))) (fun hk' => (hk hk').elim)

theorem positions (hn : 2≤N) (h : Valid q) (hv : Admits a v) :
    (axis a N v≤axis a N (point a N q) ↔ v≤point a N q) ∧
    (axis a N v<axis a N (point a N q) ↔ v<point a N q) ∧
    (axis a N v<splitRate a N ↔ v<a.hi) := by
  rw [←end_axis a N]
  exact ⟨(growing hn a).le_iff_le hv (available h hn a),
    (growing hn a).lt_iff_lt hv (available h hn a),
    (growing hn a).lt_iff_lt hv (right a)⟩

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.admissible
#print axioms Kasumi.Buried.Moment.Higher.Transfer.all_strict
#print axioms Kasumi.Buried.Moment.Higher.Transfer.interior
#print axioms Kasumi.Buried.Moment.Higher.Transfer.positions
