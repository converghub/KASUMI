import medium_acc_state
import medium_extend
import medium_local
import medium_cap
import medium_ribbon_tail

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

/-! The three coordinates are ξ, W and B = S + W²/2 with S = K R.
Only the extension past W = 0 clips W. No clipped gas state is used. -/
abbrev Jet := ℝ × ℝ × ℝ

def ahead (x : Jet) := max x.2.1 0
def gap (x : Jet) := x.2.2 - 3*(ahead x)^2/2
def turn (x : Jet) := ahead x * (2*x.1 - ahead x)
def margin (x : Jet) := 2*gap x - turn x

def rhs (x : Jet) : Jet :=
  (1,-4 + turn x / gap x,-3*ahead x-2*x.1)

def strip : Set Jet := {x | 0 < gap x ∧ 0 < margin x}

def headAt (a w s : ℝ) : Jet := (a,w,s+w^2/2)

theorem gap_cont : Continuous gap := by unfold gap ahead; fun_prop
theorem margin_cont : Continuous margin := by unfold margin turn gap ahead; fun_prop
theorem strip_open : IsOpen strip :=
  (isOpen_lt continuous_const gap_cont).inter (isOpen_lt continuous_const margin_cont)

theorem regular_rhs {x : Jet} (hg : gap x ≠ 0) : NearLip rhs x := by
  have h : NearLip (@Prod.fst ℝ (ℝ × ℝ)) x := smooth_lip contDiff_fst.contDiffAt
  have hp : NearLip ahead x :=
    (smooth_lip (contDiff_snd.fst.contDiffAt (x := x))).posPart
  have hb : NearLip (fun z : Jet => z.2.2) x :=
    smooth_lip contDiff_snd.snd.contDiffAt
  have hz : NearLip gap x := by
    unfold gap
    simpa only [pow_two, div_eq_mul_inv] using
      hb.sub (((NearLip.const 3).mul (hp.mul hp)).mul (NearLip.const (2:ℝ)⁻¹))
  have ht : NearLip turn x := hp.mul (((NearLip.const 2).mul h).sub hp)
  have hd : NearLip (fun y : ℝ × ℝ => y.1/y.2) (turn x,gap x) :=
    smooth_lip (contDiff_fst.contDiffAt.div contDiff_snd.contDiffAt hg)
  exact (NearLip.const _).pair (((NearLip.const _).add (hd.comp (g := fun y => (turn y,gap y)) (ht.pair hz))).pair
    (((NearLip.const _).mul hp).sub ((NearLip.const _).mul h)))

theorem falls {x : Jet} (hx : x ∈ strip) : (rhs x).2.1 < -2 := by
  have h := (div_lt_iff₀ hx.1).mpr (sub_pos.mp hx.2 : turn x < 2*gap x)
  change -4 + turn x/gap x < -2
  linarith

theorem head_strip {w s : ℝ} (hw : 0 < w) (hs : w^2 < s) :
    headAt (w/8) w s ∈ strip := by
  simp only [strip,headAt,mem_setOf_eq,margin,turn,gap,ahead,max_eq_left hw.le]
  constructor <;> nlinarith

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.gap_cont
#print axioms Kasumi.FreeBoundary.Medium.Driven.margin_cont
#print axioms Kasumi.FreeBoundary.Medium.Driven.strip_open
#print axioms Kasumi.FreeBoundary.Medium.Driven.regular_rhs
#print axioms Kasumi.FreeBoundary.Medium.Driven.falls
#print axioms Kasumi.FreeBoundary.Medium.Driven.head_strip
