import ImpactTangent

/-! Every normalized shock and every admissible exponent has exactly
one interior stationary response. Distinguish a fold in a single
pressure experiment from equality of two distinct material responses. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real Filter Topology

variable {a b g h z : ℝ} (p : Regime h g)
include p

theorem tilt_origin : tilt g h (-h) = 0 := by
  have hh := p.strength
  have q := tilt_formula p (show -h ≤ h by linarith)
  exact q.unique ((hasDerivAt_const g (0:ℝ)).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds p.lower] with t ht
    exact origin ht hh))

theorem tilt_end : 0 < tilt g h h := by
  obtain ⟨a,ha,hg⟩ := exists_between p.lower
  have r : Range a g h := ⟨ha,hg,p.strength,p.upper⟩
  have q := (tangents r (t := h) ⟨by linarith [p.strength],le_rfl⟩).2
  have k : 0 < convexRemainder h h := by
    have := p.strength
    unfold convexRemainder
    positivity
  exact pos_of_mul_pos_left ((add_pos (endpoint r) (mul_pos k
    (sq_pos_of_pos (sub_pos.mpr hg)))).trans_le q) (sub_nonneg.mpr hg.le)

theorem tilt_quarter : tilt g h (h/2) < 0 := by
  have he : (fun j => speed j h (h/2)) =ᶠ[𝓝 g] quarter h := by
    have hr : ContinuousAt (fun j => j*h) g := by fun_prop
    filter_upwards [lt_mem_nhds p.lower,hr.eventually (gt_mem_nhds p.upper)] with t ht hu
    exact quarter_eq ⟨p.strength,ht,hu⟩
  have hd := tilt_formula p (half_le_self p.strength.le)
  exact (hd.unique ((quarter_deriv p).congr_of_eventuallyEq he)).trans_lt (quarter_neg p)

theorem sensitivity_order : StrictMonoOn (sensitivity g h) (Icc (-h) h) := by
  intro x hx y hy hxy
  have h₀ : h < 1 := (lt_mul_of_one_lt_left p.strength p.lower).trans p.upper
  refine inc hxy (f' := fun t => (1+t)/(2*(1-g*t)^2))
    (fun _ ht => sensitivity_deriv p (ht.2.trans hy.2)) (fun t ht => ?_)
  exact div_pos (by linarith only [h₀,hx.1,ht.1])
    (mul_pos zero_lt_two (sq_pos_of_pos (at_pressure p (ht.2.le.trans hy.2))))

theorem tilt_late (hz : z ∈ Ioc (-h) h) (he : 0 ≤ tilt g h z) :
    ∀ y ∈ Ioc z h, tilt g h z < tilt g h y := by
  obtain ⟨u,hu,eqn⟩ := exists_hasDerivAt_eq_slope (tilt g h)
    (fun t => density g h t*sensitivity g h t) hz.1
    (fun _ ht => (tilt_deriv p (ht.2.trans hz.2)).continuousAt.continuousWithinAt)
    (fun _ ht => tilt_deriv p (ht.2.le.trans hz.2))
  rw [tilt_origin p,sub_zero] at eqn
  have hd := div_nonneg he (sub_nonneg.mpr hz.1.le)
  have hu' : 0 ≤ sensitivity g h u :=
    nonneg_of_mul_nonneg_right (hd.trans_eq eqn.symm) (Real.exp_pos _)
  intro y hy
  refine inc hy.1 (f' := fun t => density g h t*sensitivity g h t)
    (fun _ ht => tilt_deriv p (ht.2.trans hy.2)) (fun t ht => ?_)
  exact mul_pos (Real.exp_pos _) (hu'.trans_lt (sensitivity_order p
    ⟨hu.1.le,hu.2.le.trans hz.2⟩ ⟨hz.1.le.trans ht.1.le,ht.2.le.trans hy.2⟩
    (hu.2.trans ht.1)))

theorem tilt_station :
    ∃ c ∈ Ioo (h/2) h, tilt g h c = 0 ∧
      (∀ x ∈ Ioo (-h) c, tilt g h x < 0) ∧ (∀ x ∈ Ioc c h, 0 < tilt g h x) := by
  have hi := half_lt_self p.strength
  have hp := tilt_end p
  have hn := tilt_quarter p
  have hc : ContinuousOn (tilt g h) (Icc (h/2) h) :=
    fun _ ht => (tilt_deriv p ht.2).continuousAt.continuousWithinAt
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc hi.le hc
    (show (0:ℝ) ∈ Icc (tilt g h (h/2)) (tilt g h h) from ⟨hn.le,hp.le⟩)
  have ht : c ∈ Ioo (h/2) h := ⟨hc.1.lt_of_ne (fun h => hn.ne (h ▸ he)),
    hc.2.lt_of_ne (fun h => hp.ne' (h ▸ he))⟩
  refine ⟨c,ht,he,fun x hx => ?_,fun x hx => ?_⟩
  · have hz : x ∈ Ioc (-h) h := ⟨hx.1,hx.2.le.trans hc.2⟩
    exact lt_of_not_ge (fun h => not_lt.mpr (he.le.trans h)
      (tilt_late p hz h c ⟨hx.2,hc.2⟩))
  exact he.ge.trans_lt (tilt_late p ⟨by linarith [ht.1,p.strength],hc.2⟩ he.ge x hx)

def turn {h g : ℝ} (q : Regime h g) := Classical.choose (tilt_station q)

theorem turn_mem : turn p ∈ Ioo (h/2) h := (Classical.choose_spec (tilt_station p)).1
theorem turn_eq : tilt g h (turn p) = 0 := (Classical.choose_spec (tilt_station p)).2.1

theorem turn_sign (hz : z ∈ Ioc (-h) h) :
    (tilt g h z < 0 ↔ z < turn p) ∧ (tilt g h z = 0 ↔ z = turn p) ∧
    (0 < tilt g h z ↔ turn p < z) := by
  have k := (Classical.choose_spec (tilt_station p)).2.2
  rcases lt_trichotomy z (turn p) with e|rfl|e
  · have he := k.1 z ⟨hz.1,e⟩
    exact ⟨iff_of_true he e,iff_of_false he.ne e.ne,iff_of_false he.asymm e.asymm⟩
  · rw [turn_eq]; simp
  have he := k.2 z ⟨e,hz.2⟩
  exact ⟨iff_of_false he.asymm e.asymm,iff_of_false he.ne' e.ne',iff_of_true he e⟩

theorem turn_order {q : Regime h b} (he : g < b) : turn q < turn p := by
  have hi : turn p ∈ Ioc (-h) h := ⟨by linarith [(turn_mem p).1,p.strength],(turn_mem p).2.le⟩
  apply (turn_sign q hi).2.2.mp
  exact (turn_eq p).ge.trans_lt (strict_tilt ⟨p.lower,he,p.strength,q.upper⟩ hi)

theorem straddles {q : Regime h b} (he : g < b) (hz : z ∈ Ioc (-h) h)
    (h₁ : speed g h z = speed b h z) : z < turn p ∧ turn q < z := by
  obtain ⟨hl,hr⟩ := tangents (a := g) (c := b) ⟨p.lower,he,p.strength,q.upper⟩
    (Ioc_subset_Icc_self hz)
  have hq := sub_pos.mpr he
  have hw := p.strength
  have hk : 0 < convexRemainder h z := by
    have hu : 0 < z+h := by linarith only [hz.1]
    unfold convexRemainder
    positivity
  have hm := mul_pos hk (sq_pos_of_pos hq)
  have eg : gap g b h z = 0 := sub_eq_zero.mpr h₁.symm
  rw [eg] at hl hr
  exact ⟨(turn_sign p hz).1.mp (neg_of_mul_neg_left (by linarith only [hm,hl] :
    tilt g h z * (b-g) < 0) hq.le),
    (turn_sign q hz).2.2.mp (pos_of_mul_pos_left (by linarith only [hm,hr] :
      0 < tilt b h z * (b-g)) hq.le)⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.tilt_origin
#print axioms Kasumi.Impact.Echo.tilt_end
#print axioms Kasumi.Impact.Echo.tilt_quarter
#print axioms Kasumi.Impact.Echo.sensitivity_order
#print axioms Kasumi.Impact.Echo.tilt_late
#print axioms Kasumi.Impact.Echo.tilt_station
#print axioms Kasumi.Impact.Echo.turn_mem
#print axioms Kasumi.Impact.Echo.turn_eq
#print axioms Kasumi.Impact.Echo.turn_sign
#print axioms Kasumi.Impact.Echo.turn_order
#print axioms Kasumi.Impact.Echo.straddles
