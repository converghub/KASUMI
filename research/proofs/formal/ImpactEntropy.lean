import ImpactEntropyProbe
import ImpactEntropyState

/-! The production is a positive distribution in each fluid. The same
admissible test detects both incident shocks and exactly the nonzero
reflected shocks. The unit test evaluates the unweighted front measures
without any assumption of vanishing boundary values. -/
noncomputable section
namespace Kasumi.Impact.Window
open Coupled Wedge

variable {S : Stack} (w : Window S)

/-- Physical volume integral and all four oriented surface terms. -/
theorem entropy_physical (h : S.Oriented) (φ : Scalar) (hp : ContDiff ℝ 1 φ)
    (hs : w.Supported φ) (s : ℝ) :
    (∫ z in w.box, ∑ k, w.specificEntropy s z * mass (w.field z) k z * dx k φ z) +
      (span w.start 0 (path 0 0 S.gas.s) φ * S.gas.a.production S.gas.d +
       span 0 w.finish (path 0 0 (S.gas.tip S.liquid.load)) φ *
         S.gas.post.production (S.gas.rise S.liquid.load) +
       (span 0 S.arrive (path 0 0 S.water.s) φ * S.liquid.production S.water.d +
        span S.arrive w.finish (path S.depth S.arrive (S.water.tip S.load)) φ *
          S.water.post.production (S.water.rise S.load))) = 0 :=
  (w.entropy_balance h φ hp hs s).2

theorem production_nonneg {φ : Scalar} (hn : ∀ z, 0 ≤ φ z) :
    0 ≤ w.gasProduction φ ∧ 0 ≤ w.liquidProduction φ :=
  ⟨add_nonneg (mul_nonneg (span_nonneg _ _ _ hn) (S.gas.a.production_pos S.gas.strong).le)
    (mul_nonneg (span_nonneg _ _ _ hn) (S.gas.reflectEntropy_nonneg _)),
   add_nonneg (mul_nonneg (span_nonneg _ _ _ hn) (S.liquid.production_pos S.water.strong).le)
    (mul_nonneg (span_nonneg _ _ _ hn) (S.water.reflectEntropy_nonneg _))⟩

theorem production_totals :
    w.gasProduction 1 = (-w.start) * S.gas.a.production S.gas.d +
      w.finish * S.gas.reflectEntropy S.liquid.load ∧
    w.liquidProduction 1 = S.arrive * S.liquid.production S.water.d +
      (w.finish-S.arrive) * S.water.reflectEntropy S.load := by
  simp only [gasProduction,liquidProduction,span_one w.early.le,span_one S.time_pos.le,
    span_one (S.time_pos.trans w.late).le,span_one w.late.le,zero_sub,sub_zero,and_self]

theorem probe_span {a b t : ℝ} (l : Line) (ha : a < t) (hb : t < b)
    (hs : w.start ≤ a) (he : b ≤ w.finish) (hl : w.left < pos l t) (hr : pos l t < w.right) :
    0 < span a b l w.probe := by
  have hh : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num
  apply span_positive_at l w.probe_smooth.continuous w.probe_nonneg ![t,1/2,1/2] ⟨ha,hb⟩ hh hh
  exact (w.probe_pos _).mpr ⟨hs.trans_lt ha,hb.trans_le he,hl,hr,hh.1,hh.2,hh⟩

theorem incident_positive :
    0 < span w.start 0 (path 0 0 S.gas.s) w.probe * S.gas.a.production S.gas.d := by
  obtain ⟨t,ha,hb⟩ := exists_between w.early
  apply mul_pos _ (S.gas.a.production_pos S.gas.strong)
  apply w.probe_span _ ha hb le_rfl (S.time_pos.trans w.late).le
  · rw [path_pos,zero_add,sub_zero]
    exact w.initial.trans_lt (mul_lt_mul_of_pos_left ha S.gas.speed_pos)
  rw [path_pos,zero_add,sub_zero]
  exact (mul_neg_of_pos_of_neg S.gas.speed_pos hb).trans (S.deep.trans w.right_gt)

theorem transmitted_positive :
    0 < span 0 S.arrive (path 0 0 S.water.s) w.probe * S.liquid.production S.water.d := by
  obtain ⟨t,ha,hb⟩ := exists_between S.time_pos
  apply mul_pos _ (S.liquid.production_pos S.water.strong)
  apply w.probe_span _ ha hb w.early.le w.late.le
  · rw [path_pos,zero_add,sub_zero]
    exact w.left_neg.trans (mul_pos S.water.speed_pos ha)
  rw [path_pos,zero_add,sub_zero]
  exact (mul_lt_mul_of_pos_left hb S.water.speed_pos).trans (S.timing.trans_lt w.right_gt)

theorem gas_reflection_positive :
    0 < span 0 w.finish (path 0 0 (S.gas.tip S.liquid.load)) w.probe *
      S.gas.reflectEntropy S.liquid.load ↔ S.gas.Z < S.liquid.Z S.gas.d := by
  rw [←Fluid.load_Z,←Incident.reflectEntropy_pos]
  constructor
  · exact fun h => pos_of_mul_pos_right h (span_nonneg _ _ _ w.probe_nonneg)
  intro h
  have hd : 0 < S.gas.delta S.liquid.load :=
    lt_of_not_ge fun he => h.ne' (S.gas.entropy_release _ he).2
  obtain ⟨t,ht,hu⟩ := exists_between S.time_pos
  apply mul_pos _ h
  apply w.probe_span _ ht (hu.trans w.late) w.early.le le_rfl
  · rw [path_pos,zero_add,sub_zero,Incident.tip,if_neg (not_lt.mpr hd.le)]
    rcases le_or_gt 0 (S.gas.rear S.liquid.load) with k|k
    · exact w.left_neg.trans_le (mul_nonneg k ht.le)
    exact (w.reflection hd.ne').trans_lt (mul_lt_mul_of_neg_left (hu.trans w.late) k)
  rw [path_pos,zero_add,sub_zero]
  have e : S.gas.tip S.liquid.load < S.water.s :=
    ((S.gas.rear_order _).2.trans_eq (S.gas.transmit_v S.liquid).symm).trans S.water.faster
  exact (mul_lt_mul_of_pos_right e ht).trans ((mul_lt_mul_of_pos_left hu S.water.speed_pos).trans
    (S.timing.trans_lt w.right_gt))

theorem liquid_reflection_positive (h : S.Oriented) :
    0 < span S.arrive w.finish (path S.depth S.arrive (S.water.tip S.load)) w.probe *
      S.water.reflectEntropy S.load ↔ S.water.Z < Solid.impedance S.solid := by
  have e : S.water.Z < Solid.impedance S.solid ↔ 0 < S.water.reflectEntropy S.load := by
    rw [Incident.reflectEntropy_pos,Stack.load,Solid.load_Z]
  rw [e]
  constructor
  · exact fun k => pos_of_mul_pos_right k (span_nonneg _ _ _ w.probe_nonneg)
  intro k
  have hd : 0 < S.water.delta S.load :=
    lt_of_not_ge fun he => k.ne' (S.water.entropy_release _ he).2
  obtain ⟨t,ht,hu⟩ := exists_between w.late
  apply mul_pos _ k
  apply w.probe_span _ ht hu (w.early.trans S.time_pos).le le_rfl
  · rw [Incident.tip,if_neg (not_lt.mpr hd.le)]
    apply lt_of_lt_of_le _ (w.before_return hd.ne' t ⟨ht.le,hu.le⟩)
    rw [path_pos,zero_add,sub_zero]
    exact w.left_neg.trans (mul_pos S.water.pos (S.time_pos.trans ht))
  apply lt_of_lt_of_le _ (w.wave t ⟨ht.le,hu.le⟩ |>.trans_eq (still_pos _ _))
  rw [path_pos,path_pos]
  exact add_lt_add_left (mul_lt_mul_of_pos_right ((S.water.rear_order S.load).2.trans h)
    (sub_pos.mpr ht)) _

theorem strict_production : 0 < w.gasProduction w.probe ∧ 0 < w.liquidProduction w.probe :=
  ⟨add_pos_of_pos_of_nonneg w.incident_positive
    (mul_nonneg (span_nonneg _ _ _ w.probe_nonneg) (S.gas.reflectEntropy_nonneg _)),
   add_pos_of_pos_of_nonneg w.transmitted_positive
    (mul_nonneg (span_nonneg _ _ _ w.probe_nonneg) (S.water.reflectEntropy_nonneg _))⟩

theorem strict_entropy (h : S.Oriented) (s : ℝ) :
    (∫ z in w.box, ∑ k, w.phaseEntropy s .gas k z * dx k w.probe z) < 0 ∧
    (∫ z in w.box, ∑ k, w.phaseEntropy s .liquid k z * dx k w.probe z) < 0 ∧
    (∫ z in w.box, ∑ k, w.phaseEntropy s .solid k z * dx k w.probe z) = 0 ∧
    (∫ z in w.box, ∑ k, w.entropyFlux s k z * dx k w.probe z) < 0 := by
  obtain ⟨hg,hl⟩ := w.strict_production
  have p := fun m => (w.phase_entropy h w.probe w.probe_smooth w.probe_supported s m).2
  have t := (w.entropy_balance h w.probe w.probe_smooth w.probe_supported s).2
  exact ⟨(lt_add_of_pos_right _ hg).trans_eq (p .gas),
    (lt_add_of_pos_right _ hl).trans_eq (p .liquid),
    (add_zero _).symm.trans (p .solid),(lt_add_of_pos_right _ (add_pos hg hl)).trans_eq t⟩

end Kasumi.Impact.Window
#print axioms Kasumi.Impact.Window.entropy_physical
#print axioms Kasumi.Impact.Window.production_nonneg
#print axioms Kasumi.Impact.Window.production_totals
#print axioms Kasumi.Impact.Window.probe_span
#print axioms Kasumi.Impact.Window.incident_positive
#print axioms Kasumi.Impact.Window.transmitted_positive
#print axioms Kasumi.Impact.Window.gas_reflection_positive
#print axioms Kasumi.Impact.Window.liquid_reflection_positive
#print axioms Kasumi.Impact.Window.strict_production
#print axioms Kasumi.Impact.Window.strict_entropy
