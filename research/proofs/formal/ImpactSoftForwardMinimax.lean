import ImpactSoftForwardRisk

/-! Optimal deterministic heat recovery from both pressure sensors.
A feasible pair determines a lower bound against every estimator. The
midrange over compatible heats attains the largest such bound. The
computed prior modulus brackets that optimum on both sides of matching. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def echoDifferences (o : Shot) (R : Fluid) (L : Load) (e : ℝ) : Set ℝ :=
  {z | ∃ a b, Fits o a ∧ Fits o b ∧ |signal o R.load b-signal o R.load a| ≤ 2*e ∧
    |read o b R L-read o a R L| ≤ 2*e ∧ z = |b.heat o.d-a.heat o.d|}

def echoMinimax (o : Shot) (R : Fluid) (L : Load) (e : ℝ) :=
  sSup (echoDifferences o R L e) / 2

def echoJointCap (o : Shot) (R : Fluid) (L : Load) :=
  max 1 (quarterReferenceGain o R L) * contrastUpper o

theorem echo_joint_cap_pos (o : Shot) (R : Fluid) (L : Load) : 0 < echoJointCap o R L :=
  mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (contrast_upper_pos o)

variable {o : Shot} {a b R : Fluid} {L : Load} {e r : ℝ}

theorem echo_differences_nonempty (o : Shot) (R : Fluid) (L : Load) (he : 0 ≤ e) :
    (echoDifferences o R L e).Nonempty := by
  obtain ⟨g,hg⟩ := o.exists_exponent
  have ha := Shot.fits hg
  have hp := mul_nonneg zero_le_two he
  exact ⟨_,_,_,ha,ha,by simpa using hp,by simpa using hp,rfl⟩

theorem echo_center_prior (o : Shot) (R : Fluid) (L : Load) (e : ℝ) :
    echoSafe o R L e o.radius (echoCenter o R L e) :=
  echo_center_optimal (F := fun _ _ => o.center) (fun a ha _ _ _ _ => o.minimax.1 a ha)

theorem echo_minimax_iff (he : 0 ≤ e) :
    echoMinimax o R L e ≤ r ↔ echoSafe o R L e r (echoCenter o R L e) := by
  rw [echoMinimax,div_le_iff₀' zero_lt_two,echo_center_iff]
  have hu : BddAbove (echoDifferences o R L e) := by
    refine ⟨2*o.radius,?_⟩
    rintro _ ⟨a,b,ha,hb,hx,hy,rfl⟩
    exact echo_pair (echo_center_prior o R L e) ha hb hx hy
  constructor
  · intro h a b ha hb hx hy
    exact (le_csSup hu (show |b.heat o.d-a.heat o.d| ∈ echoDifferences o R L e from
      ⟨a,b,ha,hb,hx,hy,rfl⟩)).trans h
  intro h
  apply csSup_le (echo_differences_nonempty o R L he)
  rintro _ ⟨a,b,ha,hb,hx,hy,rfl⟩
  exact h a b ha hb hx hy

theorem echo_minimax_least (o : Shot) (R : Fluid) (L : Load) (he : 0 ≤ e) :
    IsLeast {r | ∃ F, echoSafe o R L e r F} (echoMinimax o R L e) := by
  refine ⟨⟨_,(echo_minimax_iff he).mp le_rfl⟩,?_⟩
  rintro r ⟨F,hF⟩
  exact (echo_minimax_iff he).mpr (echo_center_optimal hF)

theorem echo_joint_tolerance (ha : Fits o a) (hb : Fits o b) (hq : quarterGate o R.load)
    (h : echoJointCap o R L * relativeMismatch o R.load * |b.g.γ-a.g.γ| ≤ 2*e) :
    |signal o R.load b-signal o R.load a| ≤ 2*e ∧ |read o b R L-read o a R L| ≤ 2*e := by
  have hv := relative_upper hb ha R.load
  have ht := (abs_nonneg _).trans hv
  rw [echoJointCap,mul_assoc,mul_assoc] at h
  have hm := (mul_le_mul_of_nonneg_right
    (le_max_left (1:ℝ) (quarterReferenceGain o R L)) ht)
  rw [one_mul] at hm
  rw [←mul_assoc (contrastUpper o)] at h
  exact ⟨hv.trans (hm.trans h),(quarter_read_cap hb ha hq L).trans
    ((mul_le_mul_of_nonneg_left hv (quarter_reference_gain_pos o R L).le).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) ht).trans h))⟩

theorem echo_risk_interval (hq : quarterGate o R.load) (L : Load) (he : 0 ≤ e) :
    let m := relativeMismatch o R.load
    echoRisk o (echoJointCap o R L * m) e ≤ echoMinimax o R L e ∧
      echoMinimax o R L e ≤ echoRisk o (contrastLower o * m) e := by
  have hm := relative_nonneg o R.load
  have hu := mul_nonneg (echo_joint_cap_pos o R L).le hm
  have hl := mul_nonneg (contrast_lower_pos o).le hm
  constructor
  · apply (echo_resolution hu he).mp
    intro a b ha hb h
    obtain ⟨hx,hy⟩ := echo_joint_tolerance ha hb hq h
    exact echo_pair ((echo_minimax_iff he).mp le_rfl) ha hb hx hy
  apply (echo_minimax_iff he).mpr
  apply echo_center_iff.mpr
  intro a b ha hb hx _
  exact (echo_resolution hl he).mpr le_rfl a b ha hb ((relative_lower hb ha hq).trans hx)

theorem echo_saturation (hq : quarterGate o R.load) (he : 0 ≤ e)
    (h : echoJointCap o R L * relativeMismatch o R.load * (o.G-1) ≤ 2*e) :
    echoMinimax o R L e = o.radius := by
  have hp := mul_nonneg (echo_joint_cap_pos o R L).le (relative_nonneg o R.load)
  have hl := (echo_risk_interval hq L he).1
  rw [(echo_risk_full o hp he).mpr h] at hl
  exact le_antisymm ((echo_minimax_iff he).mpr (echo_center_prior o R L e)) hl

theorem echo_improvement (hq : quarterGate o R.load) (L : Load) (he : 0 ≤ e)
    (h : 2*e < contrastLower o * relativeMismatch o R.load * (o.G-1)) :
    echoMinimax o R L e < o.radius := by
  have hp := pos_of_mul_pos_left ((mul_nonneg zero_le_two he).trans_lt h)
    (sub_nonneg.mpr o.G_gt.le)
  have hw := (div_lt_iff₀' hp).mpr h
  refine (echo_risk_interval hq L he).2.trans_lt ?_
  rw [echoRisk,echoWidth,if_neg hp.ne',div_lt_iff₀' zero_lt_two,←o.saturation (le_refl _)]
  exact o.resolution_strict hw hw

theorem echo_matched (h : R.load.Z o.d = o.Z) (L : Load) (he : 0 ≤ e) :
    echoMinimax o R L e = o.radius := by
  apply echo_saturation (quarter_gate_of_half ((half_le_self o.Z_pos.le).trans_eq h.symm)) he
  rw [relativeMismatch,h,sub_self,abs_zero,zero_div,mul_zero,zero_mul]
  exact mul_nonneg zero_le_two he

theorem echo_exact_iff (hq : quarterGate o R.load) (L : Load) (he : 0 ≤ e) :
    echoMinimax o R L e = 0 ↔ e = 0 ∧ R.load.Z o.d ≠ o.Z := by
  obtain ⟨hl,hu⟩ := echo_risk_interval hq L he
  constructor
  · intro hz
    have hn : R.load.Z o.d ≠ o.Z := by
      intro h
      exact o.radius_pos.ne ((echo_matched h L he).symm.trans hz).symm
    refine ⟨le_antisymm (le_of_not_gt fun hp => ?_) he,hn⟩
    have hc := mul_pos (echo_joint_cap_pos o R L) (relative_pos_iff.mpr hn)
    have hv := o.resolution_strict (div_pos (mul_pos zero_lt_two hp) hc)
      (sub_pos.mpr o.G_gt)
    rw [o.width_zero] at hv
    rw [echoRisk,echoWidth,if_neg hc.ne',hz] at hl
    exact not_le.mpr (half_pos hv) hl
  rintro ⟨he',hn⟩
  have hm := relative_pos_iff.mpr hn
  have hc := mul_pos (echo_joint_cap_pos o R L) hm
  have hd := mul_pos (contrast_lower_pos o) hm
  simp only [echoRisk,echoWidth,if_neg hc.ne',if_neg hd.ne',he',mul_zero,zero_div,
    o.width_zero] at hl hu
  rw [he']
  exact le_antisymm hu hl

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.echo_joint_cap_pos
#print axioms Kasumi.Impact.Echo.echo_differences_nonempty
#print axioms Kasumi.Impact.Echo.echo_center_prior
#print axioms Kasumi.Impact.Echo.echo_minimax_iff
#print axioms Kasumi.Impact.Echo.echo_minimax_least
#print axioms Kasumi.Impact.Echo.echo_joint_tolerance
#print axioms Kasumi.Impact.Echo.echo_risk_interval
#print axioms Kasumi.Impact.Echo.echo_saturation
#print axioms Kasumi.Impact.Echo.echo_improvement
#print axioms Kasumi.Impact.Echo.echo_matched
#print axioms Kasumi.Impact.Echo.echo_exact_iff
