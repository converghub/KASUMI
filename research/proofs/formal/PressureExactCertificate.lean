import PressureExactMix
import PressureWorkComponent

/-! Both directions of certification. Every generated packet passes the independent arithmetic check, and acceptance of any packet is sufficient for the reported global relation. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {a : Data V E} (l : Labels a) (c : Engine a)

theorem packet_cap {x : ℝ} (hx : x ∈ Domain) (hp : PeakAt (objective a) x)
    (r : Report) (hr : Located (quick l c) x r) :
    ceilingQ c (makePacket l c r).dual ≤ upper r := by
  let d := r.sample.slope
  let b := side r.window d
  have ht := admissible hr.held hr.test
  have hb : (b:ℝ) ∈ Domain := admissible hr.held (side_inside hr.held d)
  have hc := fast_calibrated l c
  have hs : (d:ℝ) = rate (first a) (last a) (embed a.p)
      (embed (fastTable l c r.atParam).get) := by
    unfold d
    rw [hr.value]
    exact fast_rate l c _
  have he : (lower r:ℝ) = objective a r.atParam := by
    rw [lower,hr.value]
    exact hc.value _ ht
  obtain ⟨hu,hd⟩ := tilt_spec hr.held hc hx hp d
  have ht' : ∀ s ∈ Domain, Drift s b (tilt (quick l c) r.window d)
      (rate (first a) (last a) (embed a.p) (embed (fastTable l c r.atParam).get))
      (rate (first a) (last a) (embed a.p) (embed (fastTable l c b).get)) ≤ 0 := by
    rw [←hs,←fast_rate]
    exact hd
  have hh := pressure_cap _ _ (layouts a) (weights a) (embed a.p) (embed a.f)
    ht hb (fast_solves l c ht) (fast_solves l c hb) hu ht'
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [ceiling_embed,dual_embed,upper,Rat.cast_add,he,side_gain hr.held,Rat.cast_mul,
    Rat.cast_sub]
  change _ ≤ objective a r.atParam+((b:ℝ)-r.atParam)*d
  rw [hs]
  exact hh

theorem located_passes {x : ℝ} {r : Report} {q : ℚ} (hx : x ∈ Domain)
    (hp : PeakAt (objective a) x) (hv : Certificate (objective a) q r)
    (hr : Located (quick l c) x r) :
    check c q (sign q r) (makePacket l c r)=true := by
  rw [check,Bool.and_eq_true,decide_eq_true_iff]
  have hh : 0 ≤ r.atParam ∧ r.atParam ≤ 1 :=
    ⟨by exact_mod_cast hv.inside.1,by exact_mod_cast hv.inside.2⟩
  refine ⟨⟨hh.1,hh.2,packet_primal l c r hv.inside⟩,?_⟩
  exact tighter_certificate hv
    (Rat.cast_injective (α:=ℝ) ((packet_value l c r hv.inside).trans hv.value.symm))
    (packet_cap l c hx hp r hr)

theorem emitted_passes (q : ℚ) :
    check c q (sign q (runFast l c q)) (makePacket l c (runFast l c q))=true := by
  obtain ⟨x,hx,hp⟩ := has_peak a
  exact located_passes l c hx hp (fast_verified l c q) (fast_located l c q hx hp)

noncomputable def abstractLabels (a : Data V E) : Labels a := by
  let S := Relation.EqvGen.setoid (Near (first a))
  refine ⟨fun i => (Quotient.mk S i).out,fun e => ?_,fun h he i j hij => ?_⟩
  · exact congrArg Quotient.out (Quotient.sound (endpoint (first a) e))
  have hz : G (first a) h = 0 := by
    funext e
    exact sub_eq_zero.mpr (he e).symm
  exact locally_constant (first a) hz (Quotient.exact (Quotient.out_injective hij))

theorem available (q : ℚ) : ∃ m : Packet V, check c q (decision c q) m=true := by
  have hh := emitted_passes (abstractLabels a) c q
  rw [fast_result] at hh
  exact ⟨_,hh⟩

theorem packet_iff (q : ℚ) (s : Ordering) :
    (∃ m : Packet V, check c q s m=true) ↔ ExactOrder (objective a) q s := by
  constructor
  · rintro ⟨m,hm⟩
    exact check_sound c q s m hm
  intro he
  have hd := decides c q
  have heq : decision c q=s := by
    cases s with
    | lt => exact hd.1.mpr (he.1.mp rfl)
    | eq => exact hd.2.1.mpr (he.2.1.mp rfl)
    | gt => exact hd.2.2.mpr (he.2.2.mp rfl)
  rw [←heq]
  exact available c q

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.packet_cap
#print axioms Kasumi.PressureExact.located_passes
#print axioms Kasumi.PressureExact.emitted_passes
#print axioms Kasumi.PressureExact.available
#print axioms Kasumi.PressureExact.packet_iff
