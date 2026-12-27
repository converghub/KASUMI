import TransferLimit

/-! Finite power scans, centered or shifted. All experiment inputs may lie in any real subfield. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

variable {o e : ℝ}
variable {F : Subfield ℝ}

structure Channel (R : Type) where
  degree : ℕ
  shift : R
  error : R

def hear (a : Range) (N : ℕ) (q : ι → Channel ℝ) (i : ι) :=
  power N (q i).degree (a.lo-(q i).shift)
def errors (q : ι → Channel ℝ) (i : ι) := (q i).error
def point (a : Range) (N : ℕ) (q : ι → Channel ℝ) :=
  radiusPoint a N (hear a N q) (box (errors q))
def radius (a : Range) (N : ℕ) (q : ι → Channel ℝ) (t : ℝ) :=
  cost a N (hear a N q) (box (errors q)) t

variable {q : ι → Channel ℝ}
structure Valid (q : ι → Channel ℝ) : Prop where
  shift : ∀ i, 0≤(q i).shift
  error : ∀ i, 0≤(q i).error

theorem origin (h : Valid q) (a : Range) (i : ι) : a.lo-(q i).shift≤a.lo :=
  sub_le_self _ (h.shift i)

theorem channels (h : Valid q) (a : Range) (N : ℕ) (i : ι) :
    Probe a N (hear a N q i) := sensor _ _ (origin h a i)

theorem available (h : Valid q) (hn : 2≤N) (a : Range) : Admits a (point a N q) :=
  (greatest (channels h a N) hn (box_noise (e:=errors q) h.error)).1.1

theorem visibility (hn : 2≤N) (hv : Admits a v) (q : ι → Channel ℝ) (i : ι) :
    arc a N (hear a N q i) v=sense N (q i).degree (q i).shift ((v-a.lo)/4) := by
  rw [hear,formula_any (by omega : 0<N) _ _ hv,sub_sub_cancel]

theorem scaled (a : Range) (N : ℕ) (q : ι → Channel ℝ) (t : ℝ) :
    radius a N q t=32*t*axis a N (point a N q) := rfl

theorem field_iff [Finite ι] [Nonempty ι] (hn : 2≤N) (h : Valid q)
    (hl : a.lo∈F) (hu : a.hi∈F) (hq : ∀ i, (q i).shift∈F ∧ (q i).error∈F) :
    axis a N (point a N q)∈F ↔ point a N q∈F := by
  obtain ⟨i,hi⟩ := champion (channels h a N) hn (e:=errors q) h.error
  rw [point,hi]
  exact single_field hn (origin h a i) (h.error i) hl hu
    (F.sub_mem hl (hq i).1) (hq i).2

theorem same_field [Finite ι] [Nonempty ι] (hn : 2≤N) (h : Valid q)
    (hl : a.lo∈F) (hu : a.hi∈F) (hq : ∀ i, (q i).shift∈F ∧ (q i).error∈F)
    (ht : 0<t) (ht' : t∈F) :
    radius a N q t∈F ↔ point a N q∈F := by
  rw [scaled,←field_iff hn h hl hu hq]
  have hh := F.mul_mem (ofNat_mem F 32) ht'
  refine ⟨fun hr => ?_,F.mul_mem hh⟩
  have hs := F.div_mem hr hh
  rwa [mul_div_cancel_left₀ _ (by positivity : (32:ℝ)*t≠0)] at hs

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.origin
#print axioms Kasumi.Buried.Moment.Higher.Transfer.channels
#print axioms Kasumi.Buried.Moment.Higher.Transfer.available
#print axioms Kasumi.Buried.Moment.Higher.Transfer.visibility
#print axioms Kasumi.Buried.Moment.Higher.Transfer.scaled
#print axioms Kasumi.Buried.Moment.Higher.Transfer.field_iff
#print axioms Kasumi.Buried.Moment.Higher.Transfer.same_field
