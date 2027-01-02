import medium_ann_base

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

/-! The extra radial divergence makes the approach to the interface faster.
Extending with max(W,0) only serves to bracket the first contact. -/
def spread (z : Jet) := (1+(ahead z)^2/gap z)*(ahead z/z.1+2)
def driftR (z : Jet) : Jet := (1,(rhs z).2.1-spread z,(rhs z).2.2)
def ringDomain : Set Jet := {z | z ∈ strip ∧ 0 < z.1}

theorem div_lip {f g : Jet → ℝ} {x : Jet}
    (hf : NearLip f x) (hg : NearLip g x) (hu : g x ≠ 0) :
    NearLip (fun z => f z/g z) x := by
  have hd : NearLip (fun p : ℝ × ℝ => p.1/p.2) (f x,g x) :=
    smooth_lip (contDiff_fst.contDiffAt.div contDiff_snd.contDiffAt hu)
  exact hd.comp (g := fun z => (f z,g z)) (hf.pair hg)

theorem drift_lip {x : Jet} (hz : gap x ≠ 0) (ha : 0 < x.1) :
    NearLip driftR x := by
  have h : NearLip (fun z : Jet => z.1) x := smooth_lip contDiff_fst.contDiffAt
  have hp : NearLip ahead x :=
    (smooth_lip (contDiff_snd.fst.contDiffAt (x := x))).posPart
  have hb : NearLip (fun z : Jet => z.2.2) x := smooth_lip contDiff_snd.snd.contDiffAt
  have hp2 : NearLip (fun z => (ahead z)^2) x := by
    simpa only [pow_two] using hp.mul hp
  have hg : NearLip gap x := by
    unfold gap
    simpa only [div_eq_mul_inv] using
      hb.sub (((NearLip.const 3).mul hp2).mul (NearLip.const (2:ℝ)⁻¹))
  have hs : NearLip spread x :=
    ((NearLip.const 1).add (div_lip hp2 hg hz)).mul
      ((div_lip hp h ha.ne').add (NearLip.const 2))
  have hd := regular_rhs hz
  have h1 : NearLip (fun z => (rhs z).2.1) x :=
    (smooth_lip (f:=fun z : Jet => z.2.1) (contDiff_snd.fst.contDiffAt (x:=rhs x))).comp hd
  have h2 : NearLip (fun z => (rhs z).2.2) x :=
    (smooth_lip (f:=fun z : Jet => z.2.2) (contDiff_snd.snd.contDiffAt (x:=rhs x))).comp hd
  exact (NearLip.const _).pair ((h1.sub hs).pair h2)

theorem radial_fall {x : Jet} (h : x ∈ ringDomain) : (driftR x).2.1 < -2 := by
  have hg := h.1.1
  have ha := h.2
  have hv : 0 ≤ ahead x := le_max_right _ _
  have he : 0 ≤ spread x := by unfold spread; positivity
  exact (sub_le_self _ he).trans_lt (falls h.1)

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.div_lip
#print axioms Kasumi.FreeBoundary.Medium.Annulus.drift_lip
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radial_fall
