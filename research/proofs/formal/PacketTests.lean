import CompactFilter
import RayNumber

/-! Exact tests on one rational compact pressure witness. A silent low-order channel cannot obstruct strict feasibility. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {P : Fin m → Channel ℚ} {b l w d e : ℚ} {q₀ : ℝ}
variable {C : Fin m → Channel ℝ}
open PressureScan
variable {full : ℚ} {box : ℚ × ℚ}
variable (hn : 2≤N) (hb : (b:ℝ)=base a) (hd : (d:ℝ)=depthOf a)
    (h : Valid (liftAll P))
variable {z₀ r₀ : ℚ} {o : Ordering}

def strictTest (N : ℕ) (b d z : ℚ) (P : Fin m → Channel ℚ) :=
  let X := expand N b z
  let A := scans N P
  decide (z<shrink N b d ∧ ∀ i, N≤(P i).degree → (A.get i).get X<2*(P i).error)
def weakTest (N : ℕ) (b z : ℚ) (P : Fin m → Channel ℚ) :=
  accept N b P (scans N P) z

theorem strict_under (hn : 2≤N) (h : Valid C)
    (hu : u∈Set.Icc (0:ℝ) (shrink N (base a) (depthOf a))) :
    (u<shrink N (base a) (depthOf a) ∧ ∀ i, N≤(C i).degree →
      sense N (C i).degree (C i).shift (expand N (base a) u)<2*(C i).error)
    ↔ u<limitZ a N C := by
  have hv : u∈Set.Ico (0:ℝ) 1 :=
    ⟨hu.1,hu.2.trans_lt (range N (floor_pos a) (width_nonneg a)).2⟩
  have hp := available h hn a
  have he := interior h hn (location a N hu)
  rw [show (a.lo+4*expand N (base a) u-a.lo)/4=expand N (base a) u by ring] at he
  have hs (v : ℝ) (hl : a.lo≤v) :
      u<shrink N (base a) ((v-a.lo)/4) ↔ a.lo+4*expand N (base a) u<v := by
    conv_lhs => lhs;rw [←to_unit N (floor_pos a) hv.2]
    rw [(up N (floor_pos a)).lt_iff_lt (Set.mem_Ici.mpr (back (floor_pos a) hv N))
      (Set.mem_Ici.mpr (by linarith only [hl]))]
    constructor <;> intro hh <;> linarith only [hh]
  rw [limitZ,hs _ hp.1,he,depthOf,hs _ a.valid]

include hn hb hd h
theorem strict_correct (hz : 0≤z₀) (hz' : z₀≤shrink N b d) :
    strictTest N b d z₀ P=true ↔ (z₀:ℝ)<limitZ a N (liftAll P) := by
  have he : (z₀:ℝ)∈Set.Icc (0:ℝ) (shrink N (base a) (depthOf a)) := by
    rw [←hb,←hd,←cast_shrink]
    exact ⟨by exact_mod_cast hz,by exact_mod_cast hz'⟩
  rw [←strict_under hn h he,strictTest,decide_eq_true_eq,scans,cache_eq,
    ←Rat.cast_lt (K:=ℝ),cast_shrink,hb,hd]
  apply and_congr_right
  intro _
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [←Rat.cast_lt (K:=ℝ),planned,cast_expand,hb,Rat.cast_mul,Rat.cast_ofNat]
  rfl

theorem weak_correct (hz : 0≤z₀) (hz' : z₀≤shrink N b d) :
    weakTest N b z₀ P=true ↔ (z₀:ℝ)≤limitZ a N (liftAll P) :=
  accepts hn hb hd h z₀ hz hz'

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.strict_under
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.strict_correct
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.weak_correct
