import ImpactFieldProbe

/-! The initial wet interval has positive width on the lip. Later
contributions to the slip measure are nonnegative, including cells
whose width vanishes at one endpoint. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

variable {S : Stack} (w : Window S)

theorem probe_joint :
    0 < seamArea w.start 0 (probe w) (still 0) (still S.depth) := by
  let ψ : Scalar := fun z => probe w false ![z 0,S.depth * z 2,1,z 3]
  have hc : Continuous ψ := by
    refine (probe_smooth w false).continuous.comp
      (f := fun z : X => ![z 0,S.depth * z 2,1,z 3]) ?_
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_const.mul (continuous_apply 2)
    · exact continuous_const
    exact continuous_apply 3
  have he : seamArea w.start 0 (probe w) (still 0) (still S.depth) =
      S.depth * span w.start 0 (still 0) ψ := by
    unfold seamArea span
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    change width (still 0) (still S.depth) (p 0) *
      probe w false ![p 0,pos (still 0) (p 0) + width (still 0) (still S.depth) (p 0) * p 1,1,p 2] =
      S.depth * probe w false ![p 0,S.depth * p 1,1,p 2]
    simp only [width,still_pos,sub_zero,zero_add]
  rw [he]
  apply mul_pos S.deep
  obtain ⟨t,ha,hb⟩ := exists_between w.early
  have hh : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num
  apply span_positive_at _ hc (fun _ => probe_nonneg w false _) ![t,1/2,1/2] ⟨ha,hb⟩ hh hh
  change 0 < probe w false ![t,S.depth * (1/2),1,1/2]
  rw [probe]
  refine (w.probe_pos _).mpr ⟨ha,hb.trans (S.time_pos.trans w.late),
    w.left_neg.trans (mul_pos S.deep hh.1),?_,?_,?_,hh⟩
  · exact (mul_lt_of_lt_one_right S.deep hh.2).trans w.right_gt
  · change (0:ℝ) < (1 + -1 + 1) / 2
    norm_num
  change ((1:ℝ) + -1 + 1) / 2 < 1
  norm_num

theorem slip_nonneg {d : Setup} {a e : ℝ} {T : Ribbon} (h : Valid d a e T)
    {φ : Bool → Scalar} (hp : ∀ z, 0 ≤ φ false z) : 0 ≤ slipLoss d a e φ T := by
  refine mul_nonneg (mul_pos (by norm_num : (0:ℝ) < 4) (joint_pos d)).le ?_
  induction T with
  | gas | solid => exact le_rfl
  | liquid l r A u =>
    apply mul_nonneg A.density.le
    apply setIntegral_nonneg measurableSet_Icc
    intro z hz
    exact mul_nonneg (sub_nonneg.mpr (h _ ((footprint_iff z).mp hz).1)) (hp _)
  | join L R c q ihl ihr => exact add_nonneg (ihl h.1) (ihr h.2.1)

theorem probe_slip (d : Setup) (h : S.Oriented) (hn : Nonexpanding S) :
    0 < timeline w (fun a e => slipLoss d a e (probe w)) := by
  have hp := probe_nonneg w false
  refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ?_
    (slip_nonneg (crossing_valid d w) hp)) (slip_nonneg (coupled_valid d w h hn) hp)
  simp only [slipLoss,waiting,support,water,zero_add,add_zero]
  exact mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (joint_pos d))
    (mul_pos S.liquid.density (probe_joint w))

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.probe_joint
#print axioms Kasumi.Impact.Film.slip_nonneg
#print axioms Kasumi.Impact.Film.probe_slip
