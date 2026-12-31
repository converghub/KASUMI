import ImpactPortMatch

/-! Compare the same control-volume ledger and initial projection against three computed histories. Preserve the distinction between iteration error and residual work. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

open Coupled
variable {C : ℝ} {d : Balance.Ledger}

def numerical (u κ ν k T h : ℝ) :=
  track (drain u κ ν k) h u (reserve u κ ν T)

def run (d : Balance.Ledger) (u κ ν k T h : ℝ) (n j : ℕ) :=
  let q := curve (volume u κ ν k) u (reserve u κ ν T)
  Balance.allocation (operator (drain u κ ν k)) q (grid 0 h)
    (numerical u κ ν k T h (be u h)) (numerical u κ ν k T h (approx u h j)) n 0 T d

theorem comparison (hu : 0 < u) (hc : 0 ≤ κ) (hν : 0 ≤ ν) (hk : 0 ≤ k) (hh : 0 < h)
    (hT : grid 0 h n = T) (j : ℕ) :
    Trial gas (operator (drain u κ ν k)) (curve (volume u κ ν k) u (reserve u κ ν T))
      (grid 0 h) (numerical u κ ν k T h (be u h))
      (numerical u κ ν k T h (approx u h j)) n 0 T :=
  trial hu hh hT (empty u κ ν k) (funded_semi hu hc hν hk T)
    (funded hu hc hν hk hh hT) (feasible hu hh j n)

theorem signed (hd : Matched d u C ν k T) (hu : 0 < u) (hc : 0 ≤ κ)
    (hν : 0 ≤ ν) (hk : 0 ≤ k) (hh : 0 < h) (hn : 0 < n)
    (hT : grid 0 h n = T) (j : ℕ) :
    let v := numerical u κ ν k T h (be u h)
    let z := numerical u κ ν k T h (approx u h j)
    let op := operator (drain u κ ν k)
    let e := run d u κ ν k T h n j
    (∑ i, e i) = Balance.reading z n d ∧
    e 5 = -bias κ ν k T ∧
    e 6 = speed h n * d.drag + lag κ k T h ∧
    e 7 = damping h n j * d.drag ∧
    (e 7 = defect op (grid 0 h) z n ↔ FiveTerms.drift op (grid 0 h) v z n = 0) := by
  intro v z op e
  have tr := comparison hu hc hν hk hh hT j
  have ht : 0 < T := hT ▸ elapsed hh hn
  obtain ⟨h,hx,hy,hz,hg⟩ := Film.allocation hd.1 ht.le tr
  refine ⟨h,?_,?_,?_,hg⟩
  · unfold e run
    rw [hx,hd.2.1,tr.initial.2]
    simp only [curve,internal_eq,empty,Relax.initial_decay]
    rw [volume]
    ring
  · have he := total_port u κ ν k hh n
    have p := speed_eq u hh hn
    rw [hT] at he p
    unfold e run
    rw [hy,hd.2.2.1,p]
    simp only [numerical,track,curve,internal_eq,he,volume,resolved,release]
    ring
  have p := damping_eq u hh hn j
  rw [hT] at p
  unfold e run
  rw [hz,hd.2.2.1,p]
  simp only [numerical,track,internal_eq,unfinished]
  ring

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.comparison
#print axioms Kasumi.Impact.Port.signed
