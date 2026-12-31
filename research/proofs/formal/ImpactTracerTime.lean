import ImpactTracerInventory

/-! Recover the exact time marginal of actual mass by testing
the conservation law with a primitive in time. The expanding
liquid region is retained in this marginal. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable {F f : ℝ → ℝ}

theorem tracer_primitive (a : ℝ) (hf : Continuous f) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ ∀ t, HasDerivAt F (f t) t := by
  let G := fun t => ∫ x in a..t, f x
  have hd (t : ℝ) : HasDerivAt G (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  refine ⟨G,contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,?_⟩,hd⟩
  rw [show deriv G = f from funext (fun t => (hd t).deriv)]
  exact hf

theorem tracer_time_work (C : Current) (hp : ContDiff ℝ 1 F)
    (hd : ∀ t, HasDerivAt F (f t) t) :
    Wedge.work (fun z => F (z 0)) C = fun z => C 0 z * f (z 0) := by
  funext z
  have ht := (hp.comp (contDiff_apply ℝ ℝ (0 : Slot))).differentiable le_rfl z
  have he (k : Slot) : dx k (fun p => F (p 0)) z = f (z 0) * basis k 0 :=
    (along ht k).unique ((hd (z 0)).comp_of_eq 0 (film_coord z k 0) (by rw [ray_zero]))
  simp [Wedge.work,he,basis,Pi.single_apply]

theorem tracer_time_section (R : Row) (F : ℝ → ℝ) (t : ℝ) :
    R.sectionAt .density (fun z => F (z 0)) t = F t * R.sectionAt .density 1 t := by
  induction R with
  | cell l r B =>
    simp only [Row.sectionAt,Row.volume,slice,test,Matrix.cons_val_zero,Pi.one_apply,one_mul]
    rw [←integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_left_comm _ _ _)
  | join L R c q hl hr =>
    simp only [Row.sectionAt,Row.volume] at hl hr ⊢
    rw [hl,hr,mul_add]

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (m : Matter)

theorem tracer_time_inflow (F : ℝ → ℝ) :
    (if m = .gas then inflowMass w w.start w.finish (fun z => F (z 0)) else 0) =
      (∫ t in w.start..w.finish, F t) * feed S m := by
  rw [feed,inflowMass,←footprint_time (ordered_time w).le F]
  split
  · rfl
  exact (mul_zero _).symm

theorem tracer_stock_product (hf : Continuous f) (hp : ContDiff ℝ 1 F)
    (hd : ∀ t, HasDerivAt F (f t) t) :
    (∫ t in w.start..w.finish, stock w m t * f t) =
      F w.finish * stock w m w.finish - F w.start * stock w m w.start -
      (∫ t in w.start..w.finish, F t) * feed S m := by
  have h (t : ℝ) : HasDerivAt (stock w m) (feed S m) t := by
    have he : stock w m = fun x => stock w m 0 + x * feed S m := by
      funext x
      simp [stock]
    rw [he]
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (feed S m)).const_add (stock w m 0))
  have q (t : ℝ) : HasDerivAt (fun x => F x * stock w m x)
      (stock w m t * f t + F t * feed S m) t := by
    simpa only [mul_comm (f t) (stock w m t)] using (hd t).mul (h t)
  have h₀ : Continuous (stock w m) := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have h₁ : IntervalIntegrable (fun t => stock w m t * f t) volume w.start w.finish :=
    (h₀.mul hf).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t => F t * feed S m) volume w.start w.finish :=
    (hp.continuous.mul continuous_const).intervalIntegrable _ _
  rw [eq_sub_iff_add_eq,←intervalIntegral.integral_mul_const,
    ←intervalIntegral.integral_add h₁ h₂]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => q t) (h₁.add h₂)

theorem mass_marginal (h : S.Oriented) (hf : Continuous f) :
    IntegrableOn (fun z => materialMass d w b i m 0 z * f (z 0)) w.box volume ∧
    (∫ z in w.box, materialMass d w b i m 0 z * f (z 0)) =
      ∫ t in w.start..w.finish, stock w m t * f t := by
  obtain ⟨F,hp,hd⟩ := tracer_primitive w.start hf
  have hc : ContDiff ℝ 1 (fun z : X => F (z 0)) := hp.comp (contDiff_apply ℝ ℝ (0 : Slot))
  obtain ⟨hi,he⟩ := material_balance d w b i h hc m (fun _ _ _ => rfl)
  have hk := tracer_time_work (materialMass d w b i m) hp hd
  rw [hk] at hi
  refine ⟨hi,?_⟩
  rw [tracer_time_section,tracer_time_section,inventory_final d w b i h,
    inventory_initial,tracer_time_inflow,←tracer_stock_product w m hf hp hd] at he
  rw [←hk]
  exact he

theorem fixed_marginal (h : S.Oriented) (hm : m ≠ .gas) (hf : Continuous f) :
    (∫ z in w.box, materialMass d w b i m 0 z * f (z 0)) =
      stock w m 0 * ∫ t in w.start..w.finish, f t := by
  rw [(mass_marginal d w b i m h hf).2]
  simp only [stock,feed,if_neg hm,mul_zero,add_zero,intervalIntegral.integral_const_mul]

theorem mass_duration (h : S.Oriented) (hm : m ≠ .gas) :
    (∫ z in w.box, materialMass d w b i m 0 z) = stock w m 0 * elapsed w := by
  simpa only [mul_one,time_integral] using
    fixed_marginal d w b i m h hm (continuous_const (y := (1:ℝ)))

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.tracer_primitive
#print axioms Kasumi.Impact.Solution.tracer_time_work
#print axioms Kasumi.Impact.Solution.tracer_time_section
#print axioms Kasumi.Impact.Solution.tracer_time_inflow
#print axioms Kasumi.Impact.Solution.tracer_stock_product
#print axioms Kasumi.Impact.Solution.mass_marginal
#print axioms Kasumi.Impact.Solution.fixed_marginal
#print axioms Kasumi.Impact.Solution.mass_duration
