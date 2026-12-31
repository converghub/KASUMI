import GeneralCut

/-! Distributional divergence of a piecewise regular current. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory Finset

variable {C E : Type*} [MeasurableSpace E]

def normalFlux (J : Current) (x : X) (n : Vec) (w : ℝ) :=
  ∑ k : Slot, Fin.cases (-w) n k * J k x

def Geometry.jump (g : Geometry C E) (J : C → Current) (s : E) :=
  normalFlux (J (g.plus s)) (g.point s) (g.normal s) (g.speed s) -
  normalFlux (J (g.minus s)) (g.point s) (g.normal s) (g.speed s)

def Geometry.sheet (g : Geometry C E) (φ : Scalar) (f : E → ℝ) :=
  ∫ s, f s * φ (g.point s) ∂g.surface

def Geometry.areaOK (g : Geometry C E) (φ : Scalar) (f : E → ℝ) :=
  Integrable (fun s => f s * φ (g.point s)) g.surface

def Geometry.bulkOK (g : Geometry C E) (φ : Scalar) (f : C → Scalar) :=
  ∀ c, Integrable (fun x => f c x * φ x) (volume.restrict (g.cell c))

variable [Fintype C]
def Geometry.body (g : Geometry C E) (φ : Scalar) (f : C → Scalar) :=
  ∑ c, ∫ x in g.cell c, f c x * φ x

def Geometry.action (g : Geometry C E) (φ : Scalar) (J : C → Current) :=
  -(∑ c, ∑ k, ∫ x in g.cell c, J c k x * dx k φ x)

def Smooth (J : C → Current) := ∀ c k, ContDiff ℝ 1 (J c k)

variable {g : Geometry C E} {φ : Scalar} {J : C → Current}

omit [Fintype C] in
theorem product_integral (t : Test g.zone φ) (h : Smooth J) (c : C) (k : Slot) :
    (∫ x in g.cell c, dx k (fun y => J c k y * φ y) x) =
    (∫ x in g.cell c, J c k x * dx k φ x) + ∫ x in g.cell c, dx k (J c k) x * φ x := by
  have a : Integrable (fun x => J c k x * dx k φ x) volume :=
    ((h c k).continuous.mul (dx_cont t.smooth k)).integrable_of_hasCompactSupport
      (t.compact.fderiv_apply ℝ _).mul_left
  have b : Integrable (fun x => dx k (J c k) x * φ x) volume :=
    ((dx_cont (h c k) k).mul t.smooth.continuous).integrable_of_hasCompactSupport t.compact.mul_left
  rw [← integral_add a.restrict b.restrict]
  apply integral_congr_ae
  filter_upwards with x
  simp only [dx, fderiv_mul ((h c k).differentiable le_rfl x) (t.smooth.differentiable le_rfl x),
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.add_apply]
  ring

omit [Fintype C] in
theorem divergence_integral (t : Test g.zone φ) (h : Smooth J) (c : C) :
    (∫ x in g.cell c, divergence (J c) x * φ x) =
    ∑ k, ∫ x in g.cell c, dx k (J c k) x * φ x := by
  simp only [divergence, sum_mul]
  exact integral_finset_sum _ (fun k _ =>
    (((dx_cont (h c k) k).mul t.smooth.continuous).integrable_of_hasCompactSupport
      (μ := volume) t.compact.mul_left).restrict)

theorem surface_integral (v : Variation g) (t : Test g.zone φ) (h : Smooth J) :
    g.sheet φ (g.jump J) =
      ∑ k, ∫ s, g.edge k (fun c x => J c k x * φ x) s ∂g.surface := by
  rw [← integral_finset_sum _ (fun k _ => v.finite k (fun c x => J c k x * φ x)
    (fun c => t.product (h c k)))]
  apply integral_congr_ae
  filter_upwards with s
  simp only [Geometry.jump, normalFlux, Geometry.edge, Geometry.covector, ← sum_sub_distrib,
    sum_mul]
  apply sum_congr rfl
  intro k _
  ring

theorem distribute (v : Variation g) (t : Test g.zone φ) (h : Smooth J) :
    g.action φ J = g.body φ (fun c => divergence (J c)) + g.sheet φ (g.jump J) := by
  have gi (k : Slot) := v.gauss k (fun c x => J c k x * φ x) (fun c => t.product (h c k))
  have p := sum_congr (s₁ := univ) rfl (fun k _ => gi k)
  rw [sum_neg_distrib, ← surface_integral v t h, sum_comm] at p
  simp only [product_integral t h, sum_add_distrib] at p
  simp only [Geometry.action, Geometry.body, divergence_integral t h]
  linarith only [p]

theorem weak_equation (v : Variation g) (t : Test g.zone φ) (h : Smooth J)
    {f : C → Scalar} {a : E → ℝ}
    (d : ∀ c, divergence (J c) =ᵐ[volume.restrict (g.cell c)] f c)
    (j : g.jump J =ᵐ[g.surface] a) :
    g.action φ J = g.body φ f + g.sheet φ a := by
  rw [distribute v t h]
  congr 1
  · refine sum_congr rfl fun c _ => integral_congr_ae ?_
    filter_upwards [d c] with x hx
    exact congrArg (· * φ x) hx
  · apply integral_congr_ae
    filter_upwards [j] with s hs
    exact congrArg (· * φ (g.point s)) hs

end Kasumi.General
#print axioms Kasumi.General.product_integral
#print axioms Kasumi.General.divergence_integral
#print axioms Kasumi.General.surface_integral
#print axioms Kasumi.General.distribute
#print axioms Kasumi.General.weak_equation
