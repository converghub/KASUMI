import continuum_flow
import continuum_chamber

/-!
Construct the space-time extension needed by the three-phase equations
from smooth initial data and a smooth exchange law. A fixed unit clock
runs from physical time zero to the requested time at parameter x.
-/
noncomputable section
namespace Kasumi.Continuum.Chamber
open Coupled General General.Thermal Exchange Evolve EvolveMotion Set Filter Topology
open scoped NNReal

variable {F : Law} {K : ℝ≥0} {g u : Profile} {Y : X → ℝ → Vec}

def clock (F : Law) (x : X) (s : ℝ) (v : Vec) :=
  x 0 • F (line x (x 0 * s)) v

theorem line_smooth : ContDiff ℝ 1 (fun z : X × ℝ => line z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases
  · exact contDiff_snd
  · next j =>
      change ContDiff ℝ 1 (fun z : X × ℝ => z.1 j.succ)
      exact (contDiff_apply ℝ ℝ j.succ).comp (f := fun z : X × ℝ => z.1) contDiff_fst

theorem clock_smooth (hf : ContDiff ℝ 1 (fun z : X × Vec => F z.1 z.2)) :
    ContDiff ℝ 1 (fun z : (X × ℝ) × Vec => clock F z.1.1 z.1.2 z.2) := by
  have hx : ContDiff ℝ 1 (fun z : (X × ℝ) × Vec => z.1.1) :=
    contDiff_fst.comp contDiff_fst
  have ht := (contDiff_apply ℝ ℝ (0 : Slot)).comp hx
  exact ht.smul (hf.comp ((line_smooth.comp (hx.prodMk
    (ht.mul (contDiff_snd.comp contDiff_fst)))).prodMk contDiff_snd))

theorem clock_lip (hk : ∀ x, LipschitzWith K (F x)) (x : X) :
    Spatial (clock F x) (‖x 0‖₊ * K) 0 1 := by
  intro t _
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [clock,clock,dist_smul₀,NNReal.coe_mul,coe_nnnorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hk _).dist_le_mul _ _) (norm_nonneg _)

theorem clock_control (hk : ∀ x, LipschitzWith K (F x)) : Param.LocalControl (clock F) := by
  intro p
  refine ⟨(‖p 0‖₊ + 1) * K,?_⟩
  have cv : Continuous (fun x : X => ‖x 0‖₊) := (continuous_apply _).nnnorm
  filter_upwards [cv.continuousAt.tendsto.eventually_lt_const
    (show ‖p 0‖₊ < ‖p 0‖₊+1 from lt_add_one _)] with q hq
  exact fun t ht => (clock_lip hk q t ht).weaken (mul_le_mul_of_nonneg_right hq.le (zero_le _))

theorem clock_path (hy : Trajectories F g Y) {x : X} (hx : x ∈ box) :
    Track (clock F x) 0 1 (fun s => Y x (x 0 * s)) := by
  have hm : MapsTo (fun s => x 0 * s) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) :=
    fun _ ht => ⟨mul_nonneg hx.1 ht.1,mul_le_one₀ hx.2.1 ht.1 ht.2⟩
  intro t ht
  have h := ((hasDerivAt_id' t).const_mul (x 0)).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  rw [mul_one] at h
  exact ((hy x hx).2 _ (hm ht)).scomp t h hm

theorem smooth_extension (hf : ContDiff ℝ 1 (fun z : X × Vec => F z.1 z.2))
    (hk : ∀ x, LipschitzWith K (F x)) (hg : ContDiff ℝ 1 g) (hy : Trajectories F g Y) :
    Extends Y := by
  have a := clock_control hk
  have c := clock_smooth hf
  have b : ContDiff ℝ 1 (fun x => g (line x 0)) :=
    hg.comp (line_smooth.comp (contDiff_id.prodMk contDiff_const))
  obtain ⟨w,hi,hw⟩ := Param.trajectories a c.continuous.continuousOn (fun x => g (line x 0))
  refine ⟨fun x => w x 1,Param.smooth_endpoint a c b hi hw,fun x hx => ?_⟩
  have h0 : w x 0 = Y x (x 0 * 0) := by rw [hi,mul_zero,(hy x hx).1]
  simpa only [sample,mul_one] using EvolveMotion.unique (clock_lip hk x)
    (hw x) (clock_path hy hx) h0 (right_mem_Icc.mpr zero_le_one)

/-- No assumption on a flow, a solution or its smooth extension. -/
theorem smooth_profile (hf : ContDiff ℝ 1 (fun z : X × Vec => F z.1 z.2))
    (hk : ∀ x, LipschitzWith K (F x)) (hg : ContDiff ℝ 1 g) :
    ∃ u, ContDiff ℝ 1 u ∧ ExactRate F u ∧ ∀ x ∈ box, x 0 = 0 → u x = g x := by
  have h : Regular F K := ⟨hf.continuous,fun x _ => hk x⟩
  obtain ⟨y,hy⟩ := Exchange.trajectories h g
  obtain ⟨v,cv,hv⟩ := smooth_extension hf hk hg hy
  refine ⟨v,cv,extension_rate h hy cv hv,fun x hx ht => ?_⟩
  have hi := (hy x hx).1
  have he : line x 0 = x := by simpa only [ht] using line_self x
  rw [hv hx,sample,ht,hi,he]

end Kasumi.Continuum.Chamber
end
#print axioms Kasumi.Continuum.Chamber.line_smooth
#print axioms Kasumi.Continuum.Chamber.clock_smooth
#print axioms Kasumi.Continuum.Chamber.clock_lip
#print axioms Kasumi.Continuum.Chamber.clock_control
#print axioms Kasumi.Continuum.Chamber.clock_path
#print axioms Kasumi.Continuum.Chamber.smooth_extension
#print axioms Kasumi.Continuum.Chamber.smooth_profile
