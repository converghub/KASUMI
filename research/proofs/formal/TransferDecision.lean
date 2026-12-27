import TransferChecks
import TransferOrder

/-! An empty set of readings returns the prior cap. A channel below the order of the history cannot spuriously force a tie. -/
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
variable {B₀ r₀ d₀ e₀ : ℚ}
variable {m : ℕ} {P : Fin m → Channel ℚ}
open Ray

def verdict (N : ℕ) (r cap : ℚ) (P : Fin m → Channel ℚ) (o : Fin m → Ordering) :=
  if ∀ i, o i≠.gt then
    if r<cap ∧ ∀ i, N≤(P i).degree → o i=.lt then Ordering.gt else .eq
  else Ordering.lt

theorem rel_le {s : Ordering} (h : Rel s x y) : (s≠.gt ↔ x≤y) :=
  ⟨fun hs => not_lt.mp (fun he => hs (Ray.unique h (greater.mpr he))),
   fun ht he => (not_lt.mpr ht) (greater.mp (he ▸ h))⟩

theorem rel_lt {s : Ordering} (h : Rel s x y) : (s=.lt ↔ x<y) :=
  ⟨fun he => less.mp (he ▸ h),fun he => Ray.unique h (less.mpr he)⟩

theorem decision (hn : 2≤N) (h : Valid (liftAll P)) (hv : Admits a v)
    (hr : (r₀:ℝ)=axis a N v) {cap : ℚ} (hc : (cap:ℝ)=splitRate a N)
    {o : Fin m → Ordering} (hh : ∀ i, Rel (o i)
      (sense N (liftAll P i).degree (liftAll P i).shift ((v-a.lo)/4))
      (2*(liftAll P i).error)) :
    Rel (verdict N r₀ cap P o) (axis a N (point a N (liftAll P))) (r₀:ℝ) := by
  have hp := positions hn h hv
  have hw : (∀ i, o i≠.gt) ↔ (r₀:ℝ)≤axis a N (point a N (liftAll P)) := by
    rw [hr,hp.1,admissible h hn hv]
    exact forall_congr' (fun i => rel_le (hh i))
  have ht : (r₀<cap ∧ ∀ i, N≤(P i).degree → o i=.lt) ↔
      (r₀:ℝ)<axis a N (point a N (liftAll P)) := by
    rw [←Rat.cast_lt (K:=ℝ),hr,hc,hp.2.2,hp.2.1,interior h hn hv]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    exact imp_congr_right (fun _ => rel_lt (hh i))
  unfold verdict
  split
  · rename_i hw'
    split
    · exact greater.mpr (ht.mp ‹_›)
    exact equal.mpr (le_antisymm (not_lt.mp (ht.not.mp ‹_›)) (hw.mp hw'))
  exact less.mpr (not_le.mp (hw.not.mp ‹_›))

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.rel_le
#print axioms Kasumi.Buried.Moment.Higher.Transfer.rel_lt
#print axioms Kasumi.Buried.Moment.Higher.Transfer.decision
