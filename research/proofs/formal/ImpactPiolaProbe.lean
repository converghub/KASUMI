import ImpactPiolaSource

/-! The zero extension is genuinely inhomogeneous. A single smooth
box probe detects the axial and tangential velocity sources and the
normal column. This distinguishes all components that can be extended
by zero without a source in the open observation box. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

theorem wall_axial (ψ : Scalar) :
    wallMotion d w b 0 ψ = span S.arrive w.finish (aligned S) ψ * S.speed := by
  simp [wallMotion,span,velocityTest,axial,integral_mul_const]

theorem wall_fixed (ψ : Scalar) : wallMotion d w b 1 ψ = 0 := by
  simp [wallMotion,span,velocityTest,axial]

theorem wall_shear (ψ : Scalar) :
    wallMotion d w b 2 ψ * sign b = wallTest w (fun z => ψ z * (y b z * sign b)) * d.rate := by
  have he (z : X) (v : ℝ) :
      velocityTest d b v 2 ψ z * sign b = ψ z * (y b z * sign b) * d.rate := by
    change ψ z * (d.rate * y b z) * sign b = _
    ring
  simp only [wallMotion,wallTest,span,add_mul,←integral_mul_const,he]

theorem wall_midpoint (h : S.Oriented) {t : ℝ} (ha : S.arrive < t) (he : t < w.finish) :
    w.inside (location (aligned S) ![t,1/2,1/2]) := by
  have hl : w.left < pos (aligned S) t := by
    rw [aligned,path_pos]
    exact (w.left_neg.trans S.deep).trans
      (lt_add_of_pos_right _ (mul_pos S.speed_pos (sub_pos.mpr ha)))
  have hr : pos (aligned S) t < w.right := by
    have hw := w.wave t ⟨ha.le,he.le⟩
    rw [still_pos,path_pos] at hw
    rw [aligned,path_pos]
    exact (add_lt_add_left (mul_lt_mul_of_pos_right h (sub_pos.mpr ha)) _).trans_le hw
  have hh : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num
  exact ⟨(w.early.trans S.time_pos).trans ha,he,hl,hr,hh.1,hh.2,hh⟩

theorem signed_probe (z : X) :
    0 ≤ w.probe z * (y b z * sign b) := by
  by_cases hz : w.inside z
  · apply mul_nonneg (w.probe_nonneg _)
    obtain ⟨_,_,_,_,h₀,h₁,_⟩ := hz
    cases b <;> simp [y,sign] <;> linarith
  rw [w.probe_supported z hz,zero_mul]

variable (h : S.Oriented)
include h

theorem wall_probe :
    0 < wallTest w w.probe ∧ 0 < wallMotion d w b 0 w.probe ∧
    0 < wallMotion d w b 2 w.probe * sign b := by
  obtain ⟨t,ha,he⟩ := exists_between w.late
  have hh : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num
  have p := (w.probe_pos _).mpr (wall_midpoint w h ha he)
  have ht : 0 < span S.arrive w.finish (aligned S) w.probe :=
    span_positive_at _ w.probe_smooth.continuous w.probe_nonneg ![t,1/2,1/2] ⟨ha,he⟩ hh hh p
  rw [wall_axial,wall_shear]
  refine ⟨add_pos_of_nonneg_of_pos (span_nonneg _ _ _ w.probe_nonneg) ht,
    mul_pos ht S.speed_pos,mul_pos ?_ d.strain⟩
  have hc : Continuous (fun z => w.probe z * (y b z * sign b)) :=
    w.probe_smooth.continuous.mul ((y_smooth b).continuous.mul continuous_const)
  refine add_pos_of_nonneg_of_pos (span_nonneg _ _ _ (signed_probe w b))
    (span_positive_at _ hc (signed_probe w b) ![t,1/2,1/2] ⟨ha,he⟩ hh hh (mul_pos p ?_))
  change 0 < ((1 : ℝ)/2 + if b then 0 else -1) * sign b
  cases b <;> norm_num [sign]

theorem detected :
    0 < -(∫ z in w.box, work w.probe (solidColumn d w b i 0) z) ∧
    0 < (∫ z in w.box, work w.probe (solidEvolution d w b i 0 0) z) ∧
    0 < (∫ z in w.box, work w.probe (solidEvolution d w b i 2 0) z) * sign b := by
  obtain ⟨hc,ha,hs⟩ := wall_probe d w b h
  have hr : charge S 0 = S.solid.ρ := charge_values.1
  unfold work
  rw [(constraint_source d w b i h w.probe_smooth w.probe_supported 0).identity,
    (evolution_source d w b i h w.probe_smooth w.probe_supported 0 0).identity,
    (evolution_source d w b i h w.probe_smooth w.probe_supported 2 0).identity,
    hr,neg_neg,mul_right_comm _ S.solid.ρ (sign b)]
  exact ⟨mul_pos hc S.solid.density,mul_pos ha S.solid.density,mul_pos hs S.solid.density⟩

theorem column_zero_iff (A : Axis) :
    (∀ ψ, ContDiff ℝ 1 ψ → w.Supported ψ → Weak w ψ (solidColumn d w b i A) 0) ↔ A ≠ 0 := by
  constructor
  · rintro hk rfl
    have e : (∫ z in w.box, work w.probe (solidColumn d w b i 0) z) = 0 :=
      (hk w.probe w.probe_smooth w.probe_supported).identity
    exact (detected d w b i h).1.ne (by rw [e,neg_zero])
  exact fun ha _ hp hs => (transverse_columns d w b i h hp hs A ha).1

theorem evolution_zero_iff (j A : Axis) :
    (∀ ψ, ContDiff ℝ 1 ψ → w.Supported ψ → Weak w ψ (solidEvolution d w b i j A) 0) ↔
      A ≠ 0 ∨ j = 1 := by
  constructor
  · intro hk
    by_cases ha : A = 0
    · subst A
      have e : (∫ z in w.box, work w.probe (solidEvolution d w b i j 0) z) = 0 :=
        (hk w.probe w.probe_smooth w.probe_supported).identity
      obtain ⟨_,hp,ht⟩ := detected d w b i h
      fin_cases j
      · exact (hp.ne' e).elim
      · exact .inr rfl
      exact (ht.ne' (mul_eq_zero_of_left e _)).elim
    exact .inl ha
  rintro (ha|rfl) ψ hp hs
  · exact (transverse_columns d w b i h hp hs A ha).2 j
  simpa only [wall_fixed,zero_mul] using evolution_source d w b i h hp hs 1 A

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.wall_axial
#print axioms Kasumi.Impact.Piola.wall_fixed
#print axioms Kasumi.Impact.Piola.wall_shear
#print axioms Kasumi.Impact.Piola.wall_midpoint
#print axioms Kasumi.Impact.Piola.signed_probe
#print axioms Kasumi.Impact.Piola.wall_probe
#print axioms Kasumi.Impact.Piola.detected
#print axioms Kasumi.Impact.Piola.column_zero_iff
#print axioms Kasumi.Impact.Piola.evolution_zero_iff
