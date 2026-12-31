import grid_polynomial

/-! Certified polynomial reconstruction of the grid motion. The cost uses exact integrals of monomials and the heat uses their full Gram matrix. -/
noncomputable section

namespace Kasumi.Grid.Mesh.Polynomial
open Set MeasureTheory
variable {I R : Type} [Fintype I] [Fintype R] {g : Mesh I R}
  {h : ℝ} {m : ℕ} {c : ℕ → State I} {f u : Field I}

theorem endpoint {E : Type} [AddCommMonoid E] [Module ℝ E] (hh : 0 < h) (p : ℕ → E) :
    curve h m p h = ∑ j ∈ Finset.range (m+1), p j := by
  simp [curve, div_self hh.ne']

theorem continuous_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (m : ℕ) (p : ℕ → E) : Continuous (curve h m p) := by
  unfold curve
  exact continuous_finset_sum _ fun j _ =>
    ((continuous_id'.div_const _).pow _).smul continuous_const

omit [Fintype I] in
theorem force_curve (hm : 1 ≤ m) (t : ℝ) :
    curve h m (force f u) t = affine h f u t := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 a, curve, Finset.sum_range_succ', Finset.sum_range_succ']
  simp [force, affine, add_comm]

theorem derivative (hc : c (m+1) = 0) (t : ℝ) :
    HasDerivAt (curve h m c)
      (h⁻¹ • curve h m (fun j => ((j:ℝ)+1) • c (j+1)) t) t := by
  have hd := HasDerivAt.sum (u := Finset.range (m+1))
    (fun (i : ℕ) _ => (((hasDerivAt_id' t).div_const h).pow i).smul_const (c i))
  convert hd using 1
  dsimp only [curve]
  conv_rhs => rw [Finset.sum_range_succ']
  rw [Finset.sum_range_succ, hc, smul_zero, smul_zero, add_zero,
    Finset.smul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, one_div]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [smul_smul]
    ring_nf

end Kasumi.Grid.Mesh.Polynomial

namespace Kasumi.Grid.Mesh.Polynomial
open Set MeasureTheory
variable {I R : Type} [Fintype I] [Fintype R] {g : Mesh I R}
  {h : ℝ} {m : ℕ} {c : ℕ → State I} {f u : Field I}

omit [Fintype I] [Fintype R] in
theorem injection_curve (g : Mesh I R) (F : ℕ → Field I) (t : ℝ) :
    History.injection g (curve h m F t) =
      curve h m (fun j => History.injection g (F j)) t := by
  refine Prod.ext ?_ ?_
  · simp [History.injection,curve,Prod.fst_sum]
  funext i
  simp only [History.injection,curve,Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Finset.sum_div,mul_div_assoc]

theorem rate_curve (g : Mesh I R) (hm : 1 ≤ m) (f u : Field I) (t : ℝ) :
    g.rate (affine h f u t) (curve h m c t) =
      curve h m (fun j => g.rate (force f u j) (c j)) t := by
  have H : g.rate 0 (curve h m c t) =
      curve h m (fun j => g.rate 0 (c j)) t := by
    change History.homogeneous g _ = curve h m (fun j => History.homogeneous g (c j)) t
    simp [curve,map_sum]
  rw [History.rate_split, H, ← force_curve hm, injection_curve]
  unfold curve
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← smul_add]
    exact congrArg _ (History.rate_split g _ _).symm

theorem trial (g : Mesh I R) (hh : 0 < h) (hm : 1 ≤ m) (hc : c (m+1) = 0)
    (f u : Field I) :
    History.Trial g h (affine h f u) (curve h m c) (perturbation g h m c f u) := by
  refine ⟨(continuous_const.smul (continuous_curve h m _)).continuousOn, fun t _ => ?_⟩
  have H : curve h m (defect g h c f u) t =
      curve h m (fun j => ((j:ℝ)+1) • c (j+1)) t -
      h • g.rate (affine h f u t) (curve h m c t) := by
    rw [rate_curve g hm]
    simp only [curve,defect,smul_sub,Finset.sum_sub_distrib,Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => smul_comm _ h _)
  have A := derivative (h:=h) hc t
  unfold perturbation
  rw [H,smul_sub,inv_smul_smul₀ hh.ne',add_sub_cancel]
  exact A.hasDerivWithinAt

end Kasumi.Grid.Mesh.Polynomial

namespace Kasumi.Grid.Mesh.Polynomial
open Set MeasureTheory
variable {I R : Type} [Fintype I] [Fintype R] {g : Mesh I R}
  {h : ℝ} {m : ℕ} {c : ℕ → State I} {f u : Field I}

theorem triangle (g : Mesh I R) (x y : State I) :
    g.energyNorm (x+y) ≤ g.energyNorm x + g.energyNorm y := by
  refine le_of_sq_le_sq ?_ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have q := History.square_form g x y 1 1
  rw [one_smul,one_smul] at q
  rw [g.square_eq, q, add_sq, g.square_eq, g.square_eq]
  linarith only [History.mixed_le g x y]

theorem scale_norm (g : Mesh I R) (x : State I) {a : ℝ} (ha : 0 ≤ a) :
    g.energyNorm (a • x) = a * g.energyNorm x := by
  have u := History.square_form g x x a 0
  simp only [zero_smul,add_zero,mul_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow] at u
  unfold energyNorm
  rw [u,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]

theorem norm_sum (g : Mesh I R) (n : ℕ) (z : ℕ → State I) :
    g.energyNorm (∑ j ∈ Finset.range n, z j) ≤
      ∑ j ∈ Finset.range n, g.energyNorm (z j) := by
  induction n with
  | zero => simp [energyNorm,square,row]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact le_trans (triangle g _ _) (add_le_add_right ih _)

theorem moment (hh : 0 < h) (i : ℕ) :
    (∫ t in (0:ℝ)..h, (t/h)^i) = h / ((i:ℝ)+1) := by
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div,integral_pow,zero_pow (Nat.succ_ne_zero _),
    sub_zero,pow_succ]
  field_simp
  ring

end Kasumi.Grid.Mesh.Polynomial

namespace Kasumi.Grid.Mesh.Polynomial
open Set MeasureTheory
variable {I R : Type} [Fintype I] [Fintype R] {g : Mesh I R}
  {h : ℝ} {m : ℕ} {c : ℕ → State I} {f u : Field I}

theorem integrated_norm (g : Mesh I R) (hh : 0 < h) (z : ℕ → State I) (m : ℕ) :
    History.spend g h (fun t => h⁻¹ • curve h m z t) ≤
      ∑ j ∈ Finset.range (m+1), g.energyNorm (z j) / ((j:ℝ)+1) := by
  let p (j : ℕ) (t : ℝ) := (t/h)^j * (h⁻¹ * g.energyNorm (z j))
  have hp (j : ℕ) : Continuous (p j) := by
    unfold p
    fun_prop
  have hc : Continuous (fun t => g.energyNorm (h⁻¹ • curve h m z t)) :=
    ((History.continuous_square g).comp
      (continuous_const.smul (continuous_curve h m z))).sqrt
  apply le_trans (b := ∫ t in (0:ℝ)..h, ∑ j ∈ Finset.range (m+1), p j t)
  · refine intervalIntegral.integral_mono_on hh.le (hc.intervalIntegrable _ _)
      ((continuous_finset_sum _ fun j _ => hp j).intervalIntegrable _ _) ?_
    intro t ht
    rw [scale_norm g _ (inv_nonneg.mpr hh.le)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (norm_sum g (m+1) (fun j => (t/h)^j • z j)) (inv_nonneg.mpr hh.le))
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by
      dsimp only [p]
      rw [scale_norm g _ (pow_nonneg (div_nonneg ht.1 hh.le) j)]
      ring)
  rw [intervalIntegral.integral_finset_sum (f:=p) fun i _ => (hp i).intervalIntegrable _ _]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  dsimp only [p]
  rw [intervalIntegral.integral_mul_const, moment hh]
  field_simp
  ring

theorem cost_covers (g : Mesh I R) (hh : 0 < h) (m : ℕ) (f u : Field I) :
    History.spend g h (perturbation g h m c f u) ≤ cost g h m c f u :=
  integrated_norm g hh _ _

end Kasumi.Grid.Mesh.Polynomial

namespace Kasumi.Grid.Mesh.Polynomial
open Set MeasureTheory
variable {I R : Type} [Fintype I] [Fintype R] {g : Mesh I R}
  {h : ℝ} {m : ℕ} {c : ℕ → State I} {f u : Field I}

omit [Fintype R] in
theorem row_curve (g : Mesh I R) (t : ℝ) (r : R) :
    g.row (curve h m c t).2 r =
      ∑ j ∈ Finset.range (m+1), (t/h)^j * g.row (c j).2 r := by
  simp only [row, curve, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem heat_curve (g : Mesh I R) (k : Fin 4) (t : ℝ) :
    g.heat k (curve h m c t).2 =
      ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
      (t/h)^(i+j) * cross g k (c i).2 (c j).2 := by
  unfold heat cross
  simp_rw [row_curve, sq, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hk : g.channel r = k
  · simp only [hk, if_true]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [pow_add]
      ring
  simp [hk]

end Kasumi.Grid.Mesh.Polynomial

namespace Kasumi.Grid.Mesh.Polynomial
open Set MeasureTheory
variable {I R : Type} [Fintype I] [Fintype R] {g : Mesh I R}
  {h : ℝ} {m : ℕ} {c : ℕ → State I} {f u : Field I}

/-- Every term is integrated on the actual time interval. The last
velocity coefficient can vanish without changing the formula. -/
theorem dose_eq (g : Mesh I R) (hh : 0 < h) (m : ℕ) (c : ℕ → State I) (k : Fin 4) :
    History.dose g h k (curve h m c) = gram g h m c k := by
  let p (i j : ℕ) (t : ℝ) := (t/h)^(i+j) * cross g k (c i).2 (c j).2
  have hp (i j : ℕ) : Continuous (p i j) := by
    unfold p
    fun_prop
  let a (i : ℕ) (t : ℝ) := ∑ j ∈ Finset.range (m+1), p i j t
  have ha (i : ℕ) : Continuous (a i) := continuous_finset_sum _ fun j _ => hp i j
  unfold History.dose gram
  simp_rw [heat_curve]
  rw [intervalIntegral.integral_finset_sum (f:=a) fun i _ => (ha i).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold a
  rw [intervalIntegral.integral_finset_sum (f:=p i) fun j _ => (hp i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [p]
  rw [intervalIntegral.integral_mul_const,moment hh,Nat.cast_add]
  ring

end Kasumi.Grid.Mesh.Polynomial

end

#print axioms Kasumi.Grid.Mesh.Polynomial.endpoint
#print axioms Kasumi.Grid.Mesh.Polynomial.continuous_curve
#print axioms Kasumi.Grid.Mesh.Polynomial.force_curve
#print axioms Kasumi.Grid.Mesh.Polynomial.derivative
#print axioms Kasumi.Grid.Mesh.Polynomial.injection_curve
#print axioms Kasumi.Grid.Mesh.Polynomial.rate_curve
#print axioms Kasumi.Grid.Mesh.Polynomial.trial
#print axioms Kasumi.Grid.Mesh.Polynomial.triangle
#print axioms Kasumi.Grid.Mesh.Polynomial.scale_norm
#print axioms Kasumi.Grid.Mesh.Polynomial.norm_sum
#print axioms Kasumi.Grid.Mesh.Polynomial.moment
#print axioms Kasumi.Grid.Mesh.Polynomial.integrated_norm
#print axioms Kasumi.Grid.Mesh.Polynomial.cost_covers
#print axioms Kasumi.Grid.Mesh.Polynomial.row_curve
#print axioms Kasumi.Grid.Mesh.Polynomial.heat_curve
#print axioms Kasumi.Grid.Mesh.Polynomial.dose_eq
