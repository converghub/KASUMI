import CompactDimension

/-! A rational enclosure settles all but a narrow threshold band. Call the rank-two algorithm only when the enclosure straddles the requested threshold. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {P : Fin m → Channel ℚ} {b l w d e : ℚ} {q₀ : ℝ}
variable {C : Fin m → Channel ℝ}
open PressureScan
variable {full : ℚ} {box : ℚ × ℚ}
variable (hn : 2≤N) (hb : (b:ℝ)=base a) (hd : (d:ℝ)=depthOf a)
    (h : Valid (liftAll P))
open Ray

def screen (J : ℚ × ℚ) (r : ℚ) : Option Ordering :=
  if J.1=J.2 then some (Ray.cmp J.1 r)
  else if J.2<r then some .lt
  else if r<J.1 then some .gt
  else none

def quickOrder (n : ℕ) (b d w r : ℚ) (P : Fin m → Channel ℚ) (k : ℕ) :=
  match screen (band (n+1) b d w P k) r with
  | some s => s
  | none => heatOrder n b d w r P

theorem screen_correct (hx : x∈Set.Icc (box.1:ℝ) (box.2:ℝ)) (r : ℚ)
    {o : Ordering} (he : screen box r=some o) : Rel o x (r:ℝ) := by
  rw [screen] at he
  split at he
  · rename_i hh
    have ht : x=(box.1:ℝ) := le_antisymm (hx.2.trans_eq (by rw [hh])) hx.1
    rw [←Option.some.inj he,ht]
    exact compare_real _ _
  split at he
  · rename_i hh
    rw [←Option.some.inj he,Ray.less]
    exact hx.2.trans_lt (by exact_mod_cast hh)
  split at he
  · rename_i hh
    rw [←Option.some.inj he,Ray.greater]
    exact lt_of_lt_of_le (by exact_mod_cast hh) hx.1
  contradiction

include hb hd h
theorem shortcut (hn : 2≤n+1) (ht : (w:ℝ)∈Set.Icc (0:ℝ) (window a)) (r : ℚ) (k : ℕ) :
    quickOrder n b d w r P k=heatOrder n b d w r P := by
  rw [quickOrder]
  split
  · rename_i o he
    have ht' : 0≤w := by exact_mod_cast ht.1
    exact Ray.unique (screen_correct (bounded hn hb hd h ht k).1 r he) (exact hn hb hd h ht' r)
  rfl

include hn
theorem resolved (ht : (w:ℝ)∈Set.Icc (0:ℝ) (window a)) (k : ℕ) (r : ℚ)
    (he : screen (band N b d w P k) r=none) :
    |radius a N (liftAll P) (w:ℝ)-(r:ℝ)| < 1/10/2^k := by
  let J := band N b d w P k
  have hu : J.1≤r ∧ r≤J.2 := by
    change screen J r=none at he
    rw [screen] at he
    split at he
    · contradiction
    split at he
    · contradiction
    split at he
    · contradiction
    exact ⟨not_lt.mp ‹_›,not_lt.mp ‹_›⟩
  obtain ⟨⟨hl,hr⟩,hh⟩ := bounded hn hb hd h ht k
  have hs : (J.1:ℝ)≤(r:ℝ) := by exact_mod_cast hu.1
  have hv : (r:ℝ)≤(J.2:ℝ) := by exact_mod_cast hu.2
  rw [abs_lt]
  constructor <;> linarith only [hl,hr,hh,hs,hv]

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.screen_correct
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.shortcut
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.resolved
