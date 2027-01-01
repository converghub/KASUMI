import medium_range
import medium_balance

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Ordinary material inertia in all the tests. The system's choice of
an auxiliary metric is ignored in this definition. -/
def OrdinaryMotion (S : System H) :=
  TestMotion S (fun v w => ordinary S.L S.b v w)

def unweighted (S : System H) [FiniteDimensional ℝ H] (hv : Visible S.L S.b) : System H :=
  {S with inertia := physical hv}

theorem ordinary_iff (S : System H) [FiniteDimensional ℝ H] (hv : Visible S.L S.b)
    {q v : H} {T : ℝ} {x : ℝ → State H} :
    OrdinaryMotion S q v T x ↔ Weak (unweighted S hv) q v T x := by
  have he : (fun v w => ordinary S.L S.b v w) = bilinear (physical hv) := by
    funext v w
    rw [ordinary_integral,physical_mass]
  unfold OrdinaryMotion
  rw [he]
  rfl

def incident (M : ℝ) := 2*(M^2-1)/(3*M)

theorem prescribed {M : ℝ} (hM : 1 < M) :
    0 < incident M ∧ Reaction.mach (incident M) = M ∧ 0 < Reaction.push (incident M) := by
  have hm := one_pos.trans hM
  have hp : 0 < incident M := div_pos (by nlinarith) (by positivity)
  have hk := Reaction.mach_one hp.le
  have he : 2*M^2 = 3*incident M*M+2 := by unfold incident; field_simp; ring
  have hd : 2*(Reaction.mach (incident M) - M)*(Reaction.mach (incident M)*M+1) = 0 := by
    linear_combination M * Reaction.mach_eq (incident M) - Reaction.mach (incident M) * he
  refine ⟨hp,?_,?_⟩
  · have hn : 0 < Reaction.mach (incident M)*M+1 :=
      by have := one_pos.trans_le hk; positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hn.ne')).resolve_left
      (by norm_num))
  · rw [Reaction.push,max_eq_left hp.le]
    exact mul_pos (one_pos.trans_le hk) hp

/-- At the specified initial velocity only, the relative closing speed
is independent of the generalized probe. The wind stays fixed thereafter. -/
def pulse (M : ℝ) (v d : H) : Port H where
  μ := Measure.dirac 0
  finite := inferInstance
  K := {0}
  compact := isCompact_singleton
  inside := by simp
  probe := fun _ => d
  smooth := contDiff_const
  wind := fun _ => incident M + ⟪d,v⟫
  regular := contDiff_const

def launched (S : System H) (M : ℝ) (v d : H) : System H :=
  {S with inlet := pulse M v d}

theorem launch_mach {M : ℝ} (hM : 1 < M) (v d : H) (a : Vec) :
    Reaction.mach ((pulse M v d).wind a - ⟪(pulse M v d).probe a,v⟫) = M := by
  simpa only [pulse,add_sub_cancel_right] using (prescribed hM).2.1

variable [CompleteSpace H]

theorem launch_difference (S : System H) (M : ℝ) (v d z : H) (r : ℝ) :
    applied (launched S M v (d + r • z)) v 0 - applied (launched S M v d) v 0 =
      (Reaction.push (incident M) * r) • z := by
  simp only [applied,launched,Port.load,pulse,integral_dirac,add_sub_cancel_right,factor]
  rw [smul_add,smul_smul]
  abel

/-- Solvability for a single open ball of probes suffices. This
argument uses the acceleration at zero and no common time of existence. -/
theorem launch_ball_iff (S : System H) {q : H} (hq : q ∈ Good S.L S.b.region)
    (v : H) {M : ℝ} (hM : 1 < M) (d : H) {ε : ℝ} (hε : 0 < ε) :
    (∀ u ∈ Metric.ball d ε, ∃ T > (0:ℝ), ∃ x, OrdinaryMotion (launched S M v u) q v T x) ↔
      FiniteDimensional ℝ H ∧ Visible S.L S.b := by
  constructor
  · intro hs
    have initial (u) (hu : u ∈ Metric.ball d ε) :
        ∃ a, ∀ w, ordinary S.L S.b a w + work S.L S.b q w =
          ⟪applied (launched S M v u) v 0,w⟫ := by
      obtain ⟨T,hT,x,hx⟩ := hs u hu
      obtain ⟨a,_,ha⟩ := (hx.2 0 (left_mem_Icc.mpr hT.le)).2.2.1
      rw [hx.1] at ha
      exact ⟨a,ha⟩
    apply (all_loads_iff S.L S.b).mp
    intro z
    let r := ε / (‖z‖+1)
    have hr : 0 < r := by unfold r; positivity
    have hu : d + r • z ∈ Metric.ball d ε := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos hr]
      rw [show r = ε / (‖z‖+1) from rfl,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      linarith only [hε]
    obtain ⟨a,ha⟩ := initial d (Metric.mem_ball_self hε)
    obtain ⟨b,hb⟩ := initial _ hu
    let p := Reaction.push (incident M) * r
    have hp : 0 < p := mul_pos (prescribed hM).2.2 hr
    refine ⟨p⁻¹ • (b-a),fun w => ?_⟩
    have he := congrArg₂ (· - ·) (hb w) (ha w)
    dsimp only at he
    rw [add_sub_add_right_eq_sub,← inner_sub_left,launch_difference,real_inner_smul_left] at he
    rw [map_smul,ContinuousLinearMap.smul_apply,map_sub,ContinuousLinearMap.sub_apply,
      smul_eq_mul,he]
    exact inv_mul_cancel_left₀ hp.ne' _
  · rintro ⟨_,hv⟩ u _
    obtain ⟨T,hT,x,hx⟩ := local_existence (unweighted (launched S M v u) hv) hq v
    exact ⟨T,hT,x,(ordinary_iff (launched S M v u) hv).mpr hx⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.ordinary_iff
#print axioms Kasumi.FreeBoundary.Medium.prescribed
#print axioms Kasumi.FreeBoundary.Medium.launch_mach
#print axioms Kasumi.FreeBoundary.Medium.launch_difference
#print axioms Kasumi.FreeBoundary.Medium.launch_ball_iff
