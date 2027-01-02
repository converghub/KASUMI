import medium_gc_certificate

/-! Direct estimates of the untested material work. The data are absolute
integrals of acceleration, stress and port weights and inequalities on
displacement and gradient evaluations of a complementary test direction. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set MeasureTheory
open scoped RealInnerProductSpace
open Material.Sweep (root root_positive)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def massSize (S : System H) (a : H) :=
  ∫ x, ∑ i, |displ S.L a x i| ∂S.b.mass

def stressSize (S : System H) (q : H) :=
  (∫ x, ∑ i, ∑ j, |piola S.L 0 S.b.pressure q x i j| ∂S.b.vol) +
  ∫ x, ∑ i, ∑ j, |piola S.L 1 0 q x i j| ∂S.b.shear

theorem absolute_integral {μ : Measure Vec} {f g : Vec → ℝ} {B : ℝ}
    (hi : Integrable g μ) (h : ∀ᵐ x ∂μ, |f x| ≤ B * g x) :
    |∫ x, f x ∂μ| ≤ B * ∫ x, g x ∂μ := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul B)
    (h.mono fun _ hx => by rwa [Real.norm_eq_abs])

theorem sum_products {a b : Axis → ℝ} {U : ℝ} (h : ∀ i, |b i| ≤ U) :
    |∑ i, a i * b i| ≤ U * ∑ i, |a i| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,mul_comm U]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem mass_unseen {S : System H} {a w : H} {U : ℝ}
    (ha : ⟪a,w⟫ = 0) (hu : ∀ x ∈ S.b.region, ∀ i, |displ S.L w x i| ≤ U) :
    |bilinear S.inertia a w| ≤ U * massSize S a := by
  rw [mass_formula,ha,mul_zero,zero_add,massSize]
  exact absolute_integral (mass_integrable S.b (continuous_finset_sum _ fun i _ =>
      ((S.L.smooth i).continuous.inner continuous_const).abs))
    (S.b.mass_inside.mono fun x hx => sum_products (hu x hx))

theorem smooth_piola {L : Kernel H} {z : H × Vec} (k p : ℝ)
    (hz : 0 < vol L z.1 z.2) (i j : Axis) :
    ContDiffAt ℝ 1 (fun w : H × Vec => piola L k p w.1 w.2 i j) z := by
  have hc (a : ℝ) : ContDiffAt ℝ 1 (fun _ : H × Vec => a) z := contDiffAt_const
  have h := (smooth_inner L).contDiffAt (x := z)
  have hr := (cube_regular hz).comp z (smooth_vol L).contDiffAt
  have hj := root_positive hz
  have hs : ContDiffAt ℝ 1 (fun w : H × Vec => 2*contract (matrix L w.1 w.2)
      (matrix L w.1 w.2)/3 - root (vol L w.1 w.2)^2) z :=
    (((hc 2).mul h).div (hc 3) (by norm_num)).sub (hr.pow 2)
  have hv := ((hc 2).mul h).div ((hc 3).mul hr) (mul_ne_zero (by norm_num) hj.ne')
  have hp := (hc p).div (hr.pow 6) (pow_ne_zero _ hj.ne')
  have hd := (smooth_cof L i j).contDiffAt (x:=z)
  exact (((hc k).mul ((((hc 2).mul hs).mul (smooth_matrix L i j).contDiffAt).sub
    (hv.mul hd))).sub (hp.mul hd)).add ((hc p).mul hd)

theorem piola_unseen {S : System H} {q w : H} {G : ℝ}
    (hq : q ∈ Good S.L S.b.region)
    (hg : ∀ x ∈ S.b.region, ∀ i j, |grad S.L w x i j| ≤ G)
    (k p : ℝ) {μ : Measure Vec} [IsFiniteMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ S.b.region) :
    |∫ x, contract (piola S.L k p q x) (spatial (displ S.L w) x) ∂μ| ≤
      G * ∫ x, ∑ i, ∑ j, |piola S.L k p q x i j| ∂μ := by
  have hc : ContinuousOn (fun x => ∑ i, ∑ j, |piola S.L k p q x i j|) S.b.region :=
    continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
      fun x hx => ((smooth_piola (L:=S.L) (z:=(q,x)) k p (hq x hx) i j).continuousAt.comp
        (show ContinuousAt (fun y => (q,y)) x from
          (continuous_const.prodMk continuous_id).continuousAt)).abs.continuousWithinAt
  have hi := hc.integrableOn_compact (μ:=μ) S.b.compact
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hi
  refine absolute_integral hi (hs.mono fun x hx => ?_)
  rw [grad_displ,contract,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => sum_products (hg x hx i))

theorem stress_unseen {S : System H} {q w : H} {G : ℝ}
    (hq : q ∈ Good S.L S.b.region)
    (hg : ∀ x ∈ S.b.region, ∀ i j, |grad S.L w x i j| ≤ G) :
    |work S.L S.b q w| ≤ G * stressSize S q := by
  rw [work,stressSize,mul_add]
  exact (abs_add_le _ _).trans (add_le_add
    (piola_unseen (S:=S) hq hg _ _ S.b.vol_inside)
    (piola_unseen (S:=S) hq hg _ _ S.b.shear_inside))

variable [CompleteSpace H]

theorem port_unseen (P : Port H) (w : H) {D : ℝ} {f : Vec → ℝ}
    (h : ∀ x ∈ P.K, |⟪P.probe x,w⟫| ≤ D) (hf : Continuous f) :
    |⟪∫ x, f x • P.probe x ∂P.μ,w⟫| ≤ D * ∫ x, |f x| ∂P.μ := by
  rw [P.test w (hf.smul P.smooth.continuous)]
  refine absolute_integral (P.integrable hf.abs) (P.inside.mono fun x hx => ?_)
  rw [real_inner_smul_left,abs_mul,mul_comm D]
  exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)

def portSize (S : System H) (y : State H) :=
  (∫ x, |Reaction.push (S.inlet.wind x - ⟪S.inlet.probe x,y.2.1⟫)| ∂S.inlet.μ) +
  factor S y.2.2 * ∑ k, ∫ x, |⟪(S.ports k).probe x,y.2.1⟫| ∂(S.ports k).μ

theorem applied_unseen {S : System H} (y : State H) {w : H} {D : ℝ}
    (hi : ∀ x ∈ S.inlet.K, |⟪S.inlet.probe x,w⟫| ≤ D)
    (hp : ∀ k, ∀ x ∈ (S.ports k).K, |⟪(S.ports k).probe x,w⟫| ≤ D) :
    |⟪applied S y.2.1 y.2.2,w⟫| ≤ D * portSize S y := by
  rw [applied,inner_sub_left,real_inner_smul_left,sum_inner,portSize,mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact port_unseen _ w hi (Reaction.push_continuous.comp (S.inlet.regular.continuous.sub
      (S.inlet.smooth.continuous.inner continuous_const)))
  · rw [abs_mul,abs_of_pos (factor_positive S _),mul_left_comm D,Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (factor_positive S _).le
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
      port_unseen _ w (hp k) ((S.ports k).smooth.continuous.inner continuous_const))

theorem unseen_ports {S : System H} {y d : State H} (hy : y ∈ valid S)
    {w : H} (ha : ⟪d.2.1,w⟫ = 0) {U G D : ℝ}
    (hu : ∀ x ∈ S.b.region, ∀ i, |displ S.L w x i| ≤ U)
    (hg : ∀ x ∈ S.b.region, ∀ i j, |grad S.L w x i j| ≤ G)
    (hi : ∀ x ∈ S.inlet.K, |⟪S.inlet.probe x,w⟫| ≤ D)
    (hp : ∀ k, ∀ x ∈ (S.ports k).K, |⟪(S.ports k).probe x,w⟫| ≤ D) :
    |⟪residualVector S y d,w⟫| ≤ U * massSize S d.2.1 + G * stressSize S y.1 + D * portSize S y := by
  rw [residual_test S hy]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (mass_unseen (S:=S) ha hu) (stress_unseen (S:=S) hy hg)))
    (applied_unseen (S:=S) y hi hp))

theorem unseen_work {S : System H} {y d : State H} (hy : y ∈ valid S)
    {w : H} (ha : ⟪d.2.1,w⟫ = 0) {U G : ℝ}
    (hu : ∀ x ∈ S.b.region, ∀ i, |displ S.L w x i| ≤ U)
    (hg : ∀ x ∈ S.b.region, ∀ i j, |grad S.L w x i j| ≤ G)
    (hi : ∀ x, ⟪S.inlet.probe x,w⟫ = 0)
    (hp : ∀ k x, ⟪(S.ports k).probe x,w⟫ = 0) :
    |⟪residualVector S y d,w⟫| ≤ U * massSize S d.2.1 + G * stressSize S y.1 := by
  simpa only [zero_mul,add_zero] using unseen_ports (D:=0) hy ha hu hg
    (fun x _ => by rw [hi x,abs_zero]) (fun k x _ => by rw [hp k x,abs_zero])

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.absolute_integral
#print axioms Kasumi.FreeBoundary.Medium.Tail.sum_products
#print axioms Kasumi.FreeBoundary.Medium.Tail.mass_unseen
#print axioms Kasumi.FreeBoundary.Medium.Tail.smooth_piola
#print axioms Kasumi.FreeBoundary.Medium.Tail.piola_unseen
#print axioms Kasumi.FreeBoundary.Medium.Tail.stress_unseen
#print axioms Kasumi.FreeBoundary.Medium.Tail.port_unseen
#print axioms Kasumi.FreeBoundary.Medium.Tail.applied_unseen
#print axioms Kasumi.FreeBoundary.Medium.Tail.unseen_ports
#print axioms Kasumi.FreeBoundary.Medium.Tail.unseen_work
