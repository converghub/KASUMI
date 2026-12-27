import WallLedgerScalars
import WallLedgerContrast

/-! The four dependent reported intervals come from the same retained
energy. Keep the factor of one half in their physical convention. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork
variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)


def retainedLo (cc A : ℝ) := max 0 (cc-A) / 2
def retainedHi (cc uu : ℝ) := min cc uu / 2

theorem kept {u h : Vec E} {p : Vec V} (hu : Cert g u p h) :
    let cc := sqN (R g) (corrected g u p)
    let uu := sqN (R g) u
    let saved := sqN (R g) (P g u) / 2
    retainedLo cc (sqN (R g) h) ≤ saved ∧ saved ≤ retainedHi cc uu := by
  have ha := diagonal_bounds g h
  have hb := energy_measure g hu
  have hc := orthogonal g u
  have hd := sq_nonnegative (P g u) (R_nn g)
  have he := sq_nonnegative (Q g u) (R_nn g)
  dsimp only [retainedLo,retainedHi]
  constructor
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact max_le hd (by linarith only [ha.2,hb])
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact le_min (by linarith only [ha.1,hb]) (by linarith only [hc,he])

def linked (u v : Vec E) (a : Vec V) (lo hi : ℝ) :=
  let uu := sqN (R g) u
  let vv := sqN (R g) v
  let aa := sqN (R g) (corrected g u a)
  let keptEnergy := sqN (R g) (P g u) / 2
  let loss := sqN (R g) (Q g u) / 2
  let excess := kinetic g u v / 2
  let pErr := pressureSq g u a
  (lo ≤ keptEnergy ∧ keptEnergy ≤ hi) ∧
  (uu/2-hi ≤ loss ∧ loss ≤ uu/2-lo) ∧
  (vv/2-hi ≤ excess ∧ excess ≤ vv/2-lo) ∧
  (max 0 (aa-2*hi) ≤ pErr ∧ pErr ≤ aa-2*lo) ∧
  excess = (vv-aa)/2 + pErr/2 ∧
  (0 < vv/2-hi → 0 < excess) ∧
  (vv/2-lo < 0 → excess < 0) ∧
  (vv/2-hi = 0 → vv/2-lo = 0 → excess = 0)

theorem clipped {u h : Vec E} {p : Vec V} (hu : Cert g u p h) (v : Vec E) (a : Vec V) :
    let cc := sqN (R g) (corrected g u p)
    linked g u v a (retainedLo cc (sqN (R g) h)) (retainedHi cc (sqN (R g) u)) := by
  obtain ⟨hlo,hhi⟩ := kept g hu
  have hs := split_storage g u v a
  rw [kinetic,drift] at hs
  have hn : 0 ≤ pressureSq g u a := sq_nonnegative _ (R_nn g)
  have he := orthogonal g u
  dsimp only [linked,kinetic]
  refine ⟨⟨hlo,hhi⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨max_le hn ?_,?_⟩,?_,?_,?_,?_⟩ <;>
    intros <;> linarith

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.kept
#print axioms Kasumi.WallLedger.clipped
