import medium_natural
import medium_weighted
import medium_collapse

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H]

theorem stored_ceiling {S : System H} {q v : H} {T b t : ℝ} {x : ℝ → State H}
    (hx : OrdinaryMotion S q v b x) (ht : t ∈ Icc 0 b) (hT : b ≤ T) :
    stored S.L S.b (x t).1 ≤ allowance S q v T := by
  obtain ⟨hl,hs,hr⟩ := losses hx ht
  have hh : 0 ≤ heat (x t).2.2 := add_nonneg (Finset.sum_nonneg (fun i _ => hl i)) hs
  have hw := (work_ceiling hx ht).trans (mul_le_mul_of_nonneg_right
    (ht.2.trans hT) S.inlet.cap_nonneg)
  have h := test_conserved (ordinary_rate S.L S.b) hx ht
  unfold testInvariant testEnergy at h
  unfold allowance physicalEnergy testEnergy
  linarith only [hh,hr,hw,h,ordinary_positive S.L S.b (x t).2.1]

/-- The observation Gq can converge outside the range of G. We require
a regular recovery only in a domain containing the closure of each
energy-bounded set of observations. -/
structure Barrier (L : Kernel H) (b : Body) where
  visible : Visible L b
  domain : Set H
  domain_iff : ∀ q, gram L b q ∈ domain ↔ q ∈ Good L b.region
  trap : ∀ D : ℝ, ∃ K : Set H, IsClosed K ∧ K ⊆ domain ∧
    ∀ q ∈ Good L b.region, stored L b q ≤ D → gram L b q ∈ K
  recover : H → H
  lip : ∀ u ∈ domain, NearLip recover u
  force : ∀ q ∈ Good L b.region, gram L b (recover (gram L b q)) = stress L b q

variable (S : System H) (B : Barrier S.L S.b)

def barrierLift : Lift (weighted S) where
  visible := B.visible
  accel y := applied S (gram S.L S.b y.2.1) y.2.2 - B.recover (gram S.L S.b y.1)
  source y hy := by
    unfold net
    rw [map_sub,weighted_applied]
    exact congrArg (gram S.L S.b (applied S (gram S.L S.b y.2.1) y.2.2) - ·) (B.force y.1 hy)
  regular y hy := by
    let f := fun z : State H => (z.1,gram S.L S.b z.2.1,z.2.2)
    have hf : NearLip f y := smooth_lip (contDiff_fst.prodMk
      (((gram S.L S.b).contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))).contDiffAt
    have hg : NearLip (fun z : State H => gram S.L S.b z.1) y :=
      smooth_lip ((gram S.L S.b).contDiff.comp contDiff_fst).contDiffAt
    exact ((applied_lip S (f y)).comp hf).sub ((B.lip _ ((B.domain_iff _).mpr hy)).comp (g:=fun z : State H => gram S.L S.b z.1) hg)

include B

/-- Finite-time continuation using the observed rather than the full
velocity as the first quantity bounded by the energy. -/
theorem barrier_horizon {q : H} (hq : q ∈ Good S.L S.b.region) (v : H) {T : ℝ} (hT : 0 ≤ T) :
    ∃ x, OrdinaryMotion (weighted S) q v T x := by
  let A := barrierLift S B
  let G := gram S.L S.b
  let D := allowance (weighted S) q v T
  let V := D + ‖G‖ / 2
  simp_rw [ordinary_path_iff A]
  refine continue_path (x₀:=start q v) hT (open_valid (weighted S)) (drift_lip A)
    hq ?_
  intro b hb x hi hd
  have hx : ∀ s ∈ Ico 0 b, OrdinaryMotion (weighted S) q v s x := fun _ hs =>
    (ordinary_path_iff A).mpr ⟨hi,fun _ hu => hd _ ⟨hu.1,hu.2.trans_lt hs.2⟩⟩
  have hbound (s) (hs : s ∈ Ico 0 b) : ‖G (x s).2.1‖ ≤ V ∧ heat (x s).2.2 ≤ D :=
    ordinary_control (S:=weighted S) (hx _ hs) (right_mem_Icc.mpr hs.1) (hs.2.le.trans hb.2)
  obtain ⟨a,ha⟩ := deriv_limit (y:=fun s => G (x s).1) (d:=fun s => G (x s).2.1)
    hb.1 (fun s hs => ⟨G.hasFDerivAt.comp_hasDerivAt s (first_rate (hd s hs).2),
      (hbound s hs).1⟩)
  obtain ⟨K,hK,hsub,htrap⟩ := B.trap D
  have hu (s) (hs : s ∈ Ico 0 b) : G (x s).1 ∈ K := by
    have hm := hx s hs
    have hr := right_mem_Icc.mpr hs.1
    exact htrap _ (hm.2 s hr).1 (stored_ceiling (S:=weighted S) hm hr (hs.2.le.trans hb.2))
  have ha' : a ∈ B.domain := hsub (hK.mem_of_tendsto ha (by
    filter_upwards [Ico_mem_nhdsLT hb.1] with s hs using hu s hs))
  have hl : Tendsto (fun s => B.recover (G (x s).1)) (𝓝[<] b) (𝓝 (B.recover a)) :=
    (B.lip a ha').at_continuous.tendsto.comp ha
  have ht : ContinuousOn (fun s => B.recover (G (x s).1)) (Ico 0 b) := by
    intro s hs
    exact ((B.lip _ (hsub (hu s hs))).at_continuous.comp (f:=fun t => G (x t).1)
      (G.continuous.continuousAt.comp (f:=fun t => (x t).1)
        (first_rate (hd s hs).2).continuousAt)).continuousWithinAt
  obtain ⟨M,hM⟩ := bounded_left hb.1 ht hl
  obtain ⟨C,hC⟩ := ports_bounded S (max V D)
  have hf (s) (hs : s ∈ Ico 0 b) :
      ‖A.accel (x s)‖ ≤ C+M ∧ ‖changes (weighted S) (x s).2.1 (x s).2.2‖ ≤ C := by
    obtain ⟨hv,hh⟩ := hbound s hs
    obtain ⟨hw,hz⟩ := hC _ _ (hv.trans (le_max_left ..)) (hh.trans (le_max_right ..))
    rw [weighted_changes]
    exact ⟨(norm_sub_le _ _).trans (add_le_add hw (hM s hs)),hz⟩
  obtain ⟨w,hw⟩ := deriv_limit (y:=fun s => (x s).2.1) (d:=fun s => A.accel (x s))
    hb.1 (fun s hs => ⟨first_rate (second_rate (hd s hs).2),(hf s hs).1⟩)
  obtain ⟨P,hP⟩ := bounded_left hb.1
    (fun s hs => (first_rate (second_rate (hd s hs).2)).continuousAt.continuousWithinAt) hw
  have hu (s) (hs : s ∈ Ico 0 b) : ‖drift A (x s)‖ ≤ max P (max (C+M) C) := by
    rw [drift,Prod.norm_def,Prod.norm_def]
    exact max_le_max (hP s hs) (max_le_max (hf s hs).1 (hf s hs).2)
  obtain ⟨z,hz⟩ := deriv_limit (y:=x) (d:=fun s => drift A (x s))
    hb.1 (fun s hs => ⟨(hd s hs).2,hu s hs⟩)
  have he : G z.1 = a := tendsto_nhds_unique
    ((G.continuous.continuousAt (x:=z.1)).tendsto.comp (continuous_fst.continuousAt.tendsto.comp hz)) ha
  exact ⟨z,(B.domain_iff z.1).mp (he.symm ▸ ha'),hz⟩

theorem barrier_global {q : H} (hq : q ∈ Good S.L S.b.region) (v : H) :
    ∃ x, ∀ t : ℝ, 0 ≤ t → OrdinaryMotion (weighted S) q v t x := by
  simp_rw [ordinary_path_iff (barrierLift S B)]
  refine assemble_path (drift_lip (barrierLift S B)) (fun _ ht => ?_)
  obtain ⟨x,hx⟩ := barrier_horizon S B hq v ht
  exact ⟨x,(ordinary_path_iff (barrierLift S B)).mp hx⟩

variable {q : H} (hq : q ∈ Good S.L S.b.region)
include hq

theorem protected_pulse (v d : H) (M : ℝ) :
    ∃ x, ∀ t : ℝ, 0 ≤ t →
      OrdinaryMotion (launched (weighted S) M v (gram S.L S.b d)) q v t x := by
  rw [← weighted_launch]
  exact barrier_global (launched S M (gram S.L S.b v) d) B hq v

/-- Membership in the actual mass range, without taking its closure,
is forced already by the acceleration at the launch time. -/
theorem protected_range (v u : H) {M : ℝ} (hM : 1 < M) :
    (∃ T > (0:ℝ), ∃ x, OrdinaryMotion (launched (weighted S) M v u) q v T x) ↔
      u ∈ Set.range (gram S.L S.b) := by
  constructor
  · intro h
    have init (d : H) {T : ℝ} (hT : 0 ≤ T) {x : ℝ → State H}
        (hx : OrdinaryMotion (launched (weighted S) M v d) q v T x) :
        ∃ a : H, gram S.L S.b a = applied (launched (weighted S) M v d) v 0 -
          stress S.L S.b q := by
      obtain ⟨a,_,ha⟩ := (hx.2 0 (left_mem_Icc.mpr hT)).2.2.1
      rw [hx.1] at ha
      refine ⟨a,ext_inner_right ℝ fun w => ?_⟩
      rw [gram_inner,inner_sub_left,stress_work S.L S.b hq]
      exact eq_sub_of_add_eq (ha w)
    obtain ⟨T,hT,x,hx⟩ := h
    obtain ⟨y,hy⟩ := protected_pulse S B hq v 0 M
    rw [map_zero] at hy
    obtain ⟨a,ha⟩ := init u hT.le hx
    obtain ⟨c,hc⟩ := init 0 le_rfl (hy 0 le_rfl)
    have hd := launch_difference (weighted S) M v 0 u 1
    rw [one_smul,zero_add,mul_one] at hd
    refine ⟨(Reaction.push (incident M))⁻¹ • (a-c),?_⟩
    rw [map_smul,map_sub,ha,hc,sub_sub_sub_cancel_right,hd,
      inv_smul_smul₀ (prescribed hM).2.2.ne']
  · rintro ⟨d,rfl⟩
    obtain ⟨x,hx⟩ := protected_pulse S B hq v d M
    exact ⟨1,one_pos,x,hx 1 one_pos.le⟩

/-- The same launch has a unique forward motion or fails at time zero. -/
theorem protected_dichotomy (v u : H) {M : ℝ} (hM : 1 < M) :
    (∃ T > (0:ℝ), ∃ x, OrdinaryMotion (launched (weighted S) M v u) q v T x) ↔
      ∃ x, ∀ t : ℝ, 0 ≤ t →
        OrdinaryMotion (launched (weighted S) M v u) q v t x ∧
        ∀ y, OrdinaryMotion (launched (weighted S) M v u) q v t y → EqOn x y (Icc 0 t) := by
  constructor
  · intro h
    obtain ⟨d,rfl⟩ := (protected_range S B hq v u hM).mp h
    rw [← weighted_launch]
    let Z := launched S M (gram S.L S.b v) d
    obtain ⟨x,hx⟩ := barrier_global Z B hq v
    exact ⟨x,fun t ht => ⟨hx t ht,fun _ hy => ordinary_unique (barrierLift Z B) (hx t ht) hy⟩⟩
  · rintro ⟨x,hx⟩
    exact ⟨1,one_pos,x,(hx 1 one_pos.le).1⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.stored_ceiling
#print axioms Kasumi.FreeBoundary.Medium.barrier_horizon
#print axioms Kasumi.FreeBoundary.Medium.barrier_global
#print axioms Kasumi.FreeBoundary.Medium.protected_pulse
#print axioms Kasumi.FreeBoundary.Medium.protected_range
#print axioms Kasumi.FreeBoundary.Medium.protected_dichotomy
