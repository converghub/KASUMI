import ImpactChannel
import ImpactApexBulk

/-! Local weak formulation. Even at a fan origin the physical current
only needs a smooth extension after passage to the reference box. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge MeasureTheory

structure Panel (a b : ℝ) (l r : Line) (B : Body) : Prop where
  ordered : Ordered a b l r
  interior : ∀ z ∈ reference a b, a < z 0 → Interior B (chart l r z)
  regular : ∀ j : Channel, ∃ F, Apex.Regular a b l r (j.flow B) F

variable {B : Body} {a b : ℝ} {l r : Line} {φ : Scalar}

namespace Smooth

theorem panel (h : Smooth B) (ho : Ordered a b l r) : Panel a b l r B := by
  refine ⟨ho,fun _ _ _ => h.interior _,fun j => ⟨fun i => j.flow B i ∘ chart l r,
    fun i _ _ => ((h.flux j i).comp (Apex.chart_smooth l r)).contDiffAt,fun _ _ _ => rfl,
    fun i _ _ _ => (h.flux j i).differentiable le_rfl _,Or.inr (fun _ _ _ => rfl)⟩⟩

end Smooth

namespace Panel

theorem in_region (h : Panel a b l r B) (z : X) (hz : z ∈ region a b l r) (ht : a < z 0) :
    Interior B z := by
  rw [←chart_image h.ordered] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact h.interior y hy ht

theorem integrable (h : Panel a b l r B) (j : Channel) (hp : ContDiff ℝ 1 φ) :
    IntegrableOn (Wedge.work φ (j.flow B)) (region a b l r) volume ∧
    IntegrableOn (fun z => φ z * reversible B z) (region a b l r) volume := by
  obtain ⟨F,hf⟩ := h.regular j
  obtain ⟨G,hg⟩ := h.regular .caloric
  refine ⟨hf.work_integrable h.ordered hp,Integrable.congr (hg.source_integrable h.ordered hp) ?_⟩
  filter_upwards [Apex.ae_region h.ordered] with z hz
  rw [(h.in_region z hz.1 hz.2).div,Channel.weight,one_mul]

theorem weak (h : Panel a b l r B) (hab : a < b) (j : Channel)
    (hp : ContDiff ℝ 1 φ) :
    bulk a b l r (Wedge.work φ (j.flow B)) +
      j.weight * bulk a b l r (fun z => φ z * reversible B z) =
      slice b (pos l b) (pos r b) (test φ (j.flow B)) -
        slice a (pos l a) (pos r a) (test φ (j.flow B)) +
      (face a b r (test φ (j.flow B)) - face a b l (test φ (j.flow B))) +
        walls a b l r (test φ (j.flow B)) := by
  obtain ⟨F,hf⟩ := h.regular j
  have hd (z : X) (hz : z ∈ region a b l r) (ht : a < z 0) :=
    (h.in_region z hz ht).div j
  rw [←Apex.weak_source hab h.ordered hf (f := fun z => j.weight * reversible B z) hd hp]
  unfold bulk
  rw [←integral_const_mul]
  simp only [mul_left_comm j.weight]

end Panel

def span (a b : ℝ) (L : Line) (φ : Scalar) :=
  ∫ y in footprint a b, φ (location L y)

theorem span_one (hab : a ≤ b) (L : Line) : span a b L 1 = b - a := by
  simp [span,footprint,Measure.real,Real.volume_Icc_pi,Fin.prod_univ_three,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem span_nonneg (a b : ℝ) (L : Line) (hp : ∀ z, 0 ≤ φ z) : 0 ≤ span a b L φ :=
  integral_nonneg fun _ => hp _

def OnFace (a : ℝ) (L : Line) (l r : Body) (c q : ℝ) : Prop :=
  ∀ z : X, a < z 0 → z 1 = pos L (z 0) → Transfer l r L.s c q z

namespace OnFace

theorem nonneg {L : Line} {u v : Body} {c q : ℝ}
    (h : OnFace a L u v c q) : 0 ≤ q :=
  (h ![a+1,pos L (a+1),0,0] (lt_add_one a) rfl).nonneg

end OnFace

def edgePoint (s : ℝ) (y : Vec) : X := ![y 0,s,y 1,y 2]

theorem edge_cont (s : ℝ) : Continuous (edgePoint s) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_const
  · exact continuous_apply 1
  · exact continuous_apply 2

theorem edge_mem {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Set.MapsTo (edgePoint s) (footprint a b) (reference a b) := by
  intro y hy
  obtain ⟨u,v,w⟩ := (footprint_iff _).mp hy
  exact (reference_iff _).mpr ⟨u,hs,v,w⟩

namespace Panel

theorem trace (h : Panel a b l r B) (j : Channel) (hp : ContDiff ℝ 1 φ)
    {L : Line} (he : L = l ∨ L = r) :
    IntegrableOn (fun y => through (test φ (j.flow B)) L.s (location L y))
      (footprint a b) volume := by
  obtain ⟨F,hF⟩ := h.regular j
  obtain ⟨s,hs,heq⟩ : ∃ s ∈ Set.Icc (0:ℝ) 1, ∀ y, chart l r (edgePoint s y) = location L y := by
    rcases he with rfl|rfl
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,fun y => by simp [chart,edgePoint,location]⟩
    exact ⟨1,⟨zero_le_one,le_rfl⟩,fun y => by simp [chart,edgePoint,location,width]⟩
  let G := test (φ ∘ chart l r) F
  have hc (i : Slot) : ContinuousOn (G i) (reference a b) :=
    fun z hz => ((hF.test hp).extend i z hz).continuousAt.continuousWithinAt
  have ht : ContinuousOn (through G L.s) (reference a b) :=
    (hc 1).sub (continuousOn_const.mul (hc 0))
  refine Integrable.congr ((ht.comp (edge_cont s).continuousOn
    (edge_mem hs)).integrableOn_compact isCompact_Icc) ?_
  filter_upwards [Apex.ae_footprint a b] with y hy
  change through G L.s (edgePoint s y) = _
  rw [through,through,←heq]
  have hm : a < edgePoint s y 0 := hy
  exact congrArg₂ (· - ·) ((hF.test hp).agree 1 _ hm)
    (congrArg (L.s * ·) ((hF.test hp).agree 0 _ hm))

end Panel

theorem face_source {L : Line} {u v : Body} {c q : ℝ}
    (hl : Panel a b l L u) (hr : Panel a b L r v) (h : OnFace a L u v c q)
    (j : Channel) (hp : ContDiff ℝ 1 φ) :
    face a b L (test φ (j.flow v)) - face a b L (test φ (j.flow u)) =
      j.weight * (span a b L φ * (c+q)) := by
  unfold face span
  rw [←integral_sub (hr.trace j hp (Or.inl rfl)) (hl.trace j hp (Or.inr rfl)),
    ←integral_mul_const,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Apex.ae_footprint a b] with y hy
  rw [through_test,through_test,←mul_sub,(h (location L y) hy rfl).jump_rate]
  ring

namespace Apex

theorem constant (a b : ℝ) (l r : Line) (B : Body) (j : Channel) :
    bulk a b l r (Wedge.work 1 (j.flow B)) = 0 := by
  simp [bulk,Wedge.work,dx,show (1 : Scalar) = fun _ => 1 from rfl]

end Apex

theorem unit_test (C : Current) : test 1 C = C := by
  funext i z
  simp [test]

end Kasumi.Impact
#print axioms Kasumi.Impact.Smooth.panel
#print axioms Kasumi.Impact.Panel.in_region
#print axioms Kasumi.Impact.Panel.integrable
#print axioms Kasumi.Impact.Panel.weak
#print axioms Kasumi.Impact.span_one
#print axioms Kasumi.Impact.span_nonneg
#print axioms Kasumi.Impact.OnFace.nonneg
#print axioms Kasumi.Impact.edge_cont
#print axioms Kasumi.Impact.edge_mem
#print axioms Kasumi.Impact.Panel.trace
#print axioms Kasumi.Impact.face_source
#print axioms Kasumi.Impact.Apex.constant
#print axioms Kasumi.Impact.unit_test
