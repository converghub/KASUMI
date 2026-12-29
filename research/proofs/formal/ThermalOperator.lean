import ThermalData
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
For a fixed nonnegative symmetric resistance graph, diagonal mass
rescaling gives a self-adjoint positive semidefinite operator. Its
spectrum is common to every relaxation of every finite velocity dimension.
The coefficients are initial modal kinetic energies, including any zero
modes. Cumulative drag is an integral of the local mechanical heat rates.
-/

noncomputable section
namespace Kasumi.Thermal.Operator
open PhaseAffine PhaseDrag Finset
open scoped InnerProductSpace

variable {I A : Type*} [Fintype I] [Fintype A]
variable {k : I → I → ℝ}

def scale (d x : I → ℝ) : I → ℝ := fun i => d i * x i

def conjugate (k : I → I → ℝ) (d x : I → ℝ) := scale d (lap k (scale d x))

def op (k : I → I → ℝ) (d : I → ℝ) : Module.End ℝ (EuclideanSpace ℝ I) where
  toFun x := (WithLp.equiv 2 _).symm (conjugate k d (fun i => x i))
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp only [WithLp.equiv_symm_pi_apply, PiLp.add_apply, conjugate, scale, lap, ← mul_add,
      ← sum_add_distrib]
    apply congrArg (d i * ·)
    refine sum_congr rfl fun j _ => ?_
    ring
  map_smul' c x := by
    apply PiLp.ext
    intro i
    simp only [WithLp.equiv_symm_pi_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul,
      conjugate, scale, lap, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring

theorem transfer (d x y : I → ℝ) :
    dot x (scale d y) = dot (scale d x) y := by
  unfold dot scale
  refine sum_congr rfl fun i _ => ?_
  ring

theorem inner_dot (x y : EuclideanSpace ℝ I) :
    ⟪x,y⟫_ℝ = dot (fun i => y i) (fun i => x i) := by
  simp [PiLp.inner_apply, RCLike.inner_apply, dot]

theorem symmetric (hk : Symm k) (d : I → ℝ) : (op k d).IsSymmetric := by
  intro x y
  rw [real_inner_comm (op k d y), inner_dot, inner_dot]
  change dot _ (conjugate k d _) = dot _ (conjugate k d _)
  unfold conjugate
  rw [transfer,transfer,self_adjoint hk]

theorem nonnegative_form (hk : Law k) (d x : I → ℝ) : 0 ≤ dot x (conjugate k d x) := by
  rw [conjugate, transfer]
  let v := fun i (_ : Unit) => scale d x i
  have hn : 0 ≤ ∑ i, heat v k i := sum_nonneg fun i _ => nonnegative v hk i
  rw [work v hk.1] at hn
  simpa only [dot, v, force, Fintype.sum_unique] using hn

/-- An orthogonal decomposition of the mass-scaled Laplacian with no
connectivity, rank or simplicity assumptions. -/
theorem eigensystem (hk : Law k) (d : I → ℝ) :
    ∃ (L : Fin (Fintype.card I) → ℝ) (u : Fin (Fintype.card I) → I → ℝ),
      (∀ i, 0 ≤ L i) ∧
      (∀ i j, conjugate k d (u i) j = L i * u i j) ∧
      ∀ x : I → ℝ, (∑ i, (dot (u i) x)^2) = ∑ j, (x j)^2 := by
  let h := symmetric hk.1 d
  let B := h.eigenvectorBasis finrank_euclideanSpace
  let L := h.eigenvalues finrank_euclideanSpace
  let u := fun i j => B i j
  have eigen (i) (j) : conjugate k d (u i) j = L i * u i j := by
    have e : op k d (B i) = L i • B i := h.apply_eigenvectorBasis finrank_euclideanSpace i
    exact congrArg (fun x : EuclideanSpace ℝ I => x j) e
  refine ⟨L, u, ?_, eigen, ?_⟩
  · intro i
    have hu : dot (u i) (u i) = 1 := by
      have h₁ := (orthonormal_iff_ite.mp B.orthonormal) i i
      rw [if_pos rfl, inner_dot] at h₁
      exact h₁
    have he : dot (u i) (conjugate k d (u i)) = L i * dot (u i) (u i) := by
      unfold dot
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [eigen]
      ring
    rw [hu, mul_one] at he
    exact (nonnegative_form hk d (u i)).trans_eq he
  · intro x
    let y : EuclideanSpace ℝ I := (WithLp.equiv 2 _).symm x
    have he := B.sum_inner_mul_inner y y
    have hc (i) : ⟪B i, y⟫_ℝ = ⟪y, B i⟫_ℝ := real_inner_comm _ _
    simp only [hc, inner_dot, ← pow_two] at he
    conv_rhs => simp only [pow_two]
    exact he

variable {d : I → ℝ}

theorem decay {f : ℝ → ℝ} {l t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s, 0 ≤ s → HasDerivAt f (-(l * f s)) s) :
    f t = f 0 * Real.exp (-l*t) := by
  have hc : ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun z => f z * Real.exp (l*z)) 0 s := by
    intro s hs
    convert (hd s hs.1).mul (((hasDerivAt_id' s).const_mul l).exp) using 1
    ring
  have he := PhaseODE.constant_ends ht hc
  simp only [mul_zero, Real.exp_zero, mul_one] at he
  rw [← he, mul_assoc, ← Real.exp_add]
  ring_nf
  rw [Real.exp_zero, mul_one]

theorem mode {u : I → ℝ} {l : ℝ} (hk : Symm k)
    (he : ∀ j, conjugate k d u j = l * u j)
    {x : ℝ → I → ℝ} (hx : ∀ s, 0 ≤ s → ∀ i,
      HasDerivAt (fun z => x z i) (-conjugate k d (x s) i) s)
    {t : ℝ} (ht : 0 ≤ t) :
    dot u (x t) = dot u (x 0) * Real.exp (-l*t) := by
  apply decay (f := fun z => dot u (x z)) ht
  intro s hs
  have h := HasDerivAt.sum (u:=univ) (fun i _ => (hx s hs i).const_mul (u i))
  have hw : dot u (conjugate k d (x s)) = l * dot u (x s) := by
    calc
      _ = dot (x s) (conjugate k d u) := by
        unfold conjugate
        rw [transfer,transfer,self_adjoint hk]
      _ = _ := by
        unfold dot
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [he]
        ring
  rw [← hw]
  simpa only [dot, mul_neg, sum_neg_distrib] using h

variable {m : I → ℝ} {v : ℝ → I → A → ℝ}

/-- Constant positive masses and fixed drag in the resistance convention. -/
def MassFlow (k : I → I → ℝ) (m : I → ℝ) (v : ℝ → I → A → ℝ) :=
  ∀ t, 0 ≤ t → ∀ i a, HasDerivAt (fun s => v s i a) (-force (v t) k i a / m i) t

def scaled (m : I → ℝ) (v : I → A → ℝ) (a : A) (i : I) := √(m i) * v i a

def inverse (m : I → ℝ) (i : I) := 1 / √(m i)

omit [Fintype A] in
theorem transformed (hm : ∀ i, 0 < m i) (hv : MassFlow k m v)
    (a : A) (t : ℝ) (ht : 0 ≤ t) (i : I) :
    HasDerivAt (fun z => scaled m (v z) a i)
      (-conjugate k (inverse m) (scaled m (v t) a) i) t := by
  have he : scale (inverse m) (scaled m (v t) a) = fun j => v t j a := by
    funext j
    have hj := Real.sqrt_pos.mpr (hm j)
    simp only [scale, inverse, scaled]
    field_simp
  have hi := Real.sqrt_pos.mpr (hm i)
  have hi' := hm i
  convert (hv t ht i a).const_mul (√(m i)) using 1
  rw [conjugate, he]
  simp only [force, scale, inverse]
  field_simp
  calc
    _ = lap k (fun j => v t j a) i * (√(m i))^2 := by rw [Real.sq_sqrt hi'.le]
    _ = _ := by ring

def weight (m u : I → ℝ) (v : I → A → ℝ) :=
  ∑ a, (dot u (scaled m v a))^2/2

theorem sum_weight {J : Type*} [Fintype J] (hm : ∀ i, 0 < m i) (u : J → I → ℝ)
    (hu : ∀ x : I → ℝ, (∑ i, (dot (u i) x)^2) = ∑ j, (x j)^2) (w : I → A → ℝ) :
    (∑ i, weight m (u i) w) = PhaseODE.kinetic m w := by
  unfold weight PhaseODE.kinetic
  rw [sum_comm, sum_comm (f:=fun i a => m i * (w i a)^2 / 2)]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_div, hu, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [scaled, mul_pow, Real.sq_sqrt (hm j).le]

theorem weight_drop (hk : Symm k) (hm : ∀ i, 0 < m i) (hv : MassFlow k m v)
    {u : I → ℝ} {l : ℝ} (he : ∀ j, conjugate k (inverse m) u j = l * u j)
    {t : ℝ} (ht : 0 ≤ t) :
    weight m u (v 0) - weight m u (v t) = weight m u (v 0) * response l t := by
  unfold weight response
  rw [← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have hd := mode (x:=fun z => scaled m (v z) a) hk he (transformed hm hv a) ht
  rw [hd, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  rw [show -l*t + -l*t = -2*l*t by ring]
  ring

theorem heating (hk : Law k) (hm : ∀ i, 0 < m i) (hv : MassFlow k m v)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => -PhaseODE.kinetic m (v s)) (∑ i, heat (v t) k i) t := by
  have hd (i : I) (a : A) :
      HasDerivAt (fun s => m i * (v s i a)^2/2) (-(v t i a * force (v t) k i a)) t := by
    have hi := hm i
    convert (((hv t ht i a).pow 2).const_mul (m i)).div_const 2 using 1
    norm_num
    field_simp
    ring
  have hsum := HasDerivAt.sum (u:=univ) (fun i _ =>
    HasDerivAt.sum (u:=univ) (fun a _ => hd i a))
  simpa only [PhaseODE.kinetic, work _ hk.1, dot, sum_neg_distrib, neg_neg] using hsum.neg

theorem mass_integrated (hk : Law k) (hm : ∀ i, 0 < m i) (hv : MassFlow k m v)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, ∑ i, heat (v s) k i) =
      PhaseODE.kinetic m (v 0) - PhaseODE.kinetic m (v t) := by
  have hd : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun z => -PhaseODE.kinetic m (v z)) (∑ i, heat (v s) k i) s := by
    rw [Set.uIcc_of_le ht]
    exact fun s hs => heating hk hm hv s hs.1
  have hc : ContinuousOn (fun s => ∑ i, heat (v s) k i) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    have h (i a) : ContinuousOn (fun s => v s i a) (Set.Icc 0 t) :=
      fun s hs => (hv s hs.1 i a).continuousAt.continuousWithinAt
    unfold heat dist2
    exact continuousOn_finset_sum _ fun i _ => (continuousOn_finset_sum _ fun j _ =>
      continuousOn_const.mul (continuousOn_finset_sum _ fun a _ =>
        ((h i a).sub (h j a)).pow 2)).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

universe u

/-- The fixed graph and masses alone determine the rates. The initial
velocity field determines the nonnegative strengths. -/
theorem mass_spectral (hk : Law k) (hm : ∀ i, 0 < m i) :
    ∃ L : Fin (Fintype.card I) → ℝ, (∀ i, 0 ≤ L i) ∧
      ∀ {A : Type u} [Fintype A] (v : ℝ → I → A → ℝ), MassFlow k m v →
        ∃ p, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = PhaseODE.kinetic m (v 0) ∧
          ∀ t, 0 ≤ t → (∫ s in (0:ℝ)..t, ∑ i, heat (v s) k i) = signal L p t := by
  obtain ⟨L, u, hL, he, hu⟩ := eigensystem hk (inverse m)
  refine ⟨L, hL, ?_⟩
  intro A _ v hv
  refine ⟨fun i => weight m (u i) (v 0), ?_, sum_weight hm u hu _, ?_⟩
  · exact fun _ => sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
  intro t ht
  rw [mass_integrated hk hm hv ht, ←sum_weight hm u hu, ←sum_weight hm u hu,
    ←sum_sub_distrib]
  exact sum_congr rfl fun i _ => weight_drop hk.1 hm hv (he i) ht

def kinetic (v : I → A → ℝ) := ∑ i, PhaseDrag.sq v i / 2

def Flow (k : I → I → ℝ) (v : ℝ → I → A → ℝ) :=
  ∀ t, 0 ≤ t → ∀ i a, HasDerivAt (fun s => v s i a) (-force (v t) k i a) t

omit [Fintype A] in
theorem unit_mass (hv : Flow k v) : MassFlow k (fun _ => 1) v := by
  simpa only [MassFlow, div_one] using hv

theorem unit_kinetic (w : I → A → ℝ) :
    PhaseODE.kinetic (fun _ => 1) w = kinetic w := by
  simp only [PhaseODE.kinetic, kinetic, PhaseDrag.sq, one_mul, sum_div]

theorem integrated (hk : Law k) (hv : Flow k v) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, ∑ i, heat (v s) k i) = kinetic (v 0) - kinetic (v t) := by
  rw [mass_integrated hk (fun _ => zero_lt_one) (unit_mass hv) ht, unit_kinetic, unit_kinetic]

theorem spectral (hk : Law k) :
    ∃ L : Fin (Fintype.card I) → ℝ, (∀ i, 0 ≤ L i) ∧
      ∀ (v : ℝ → I → A → ℝ), Flow k v →
        ∃ p, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = kinetic (v 0) ∧
          ∀ t, 0 ≤ t → kinetic (v 0) - kinetic (v t) = signal L p t := by
  obtain ⟨L, hl, h⟩ := mass_spectral hk (m:=fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨L, hl, ?_⟩
  intro v hv
  obtain ⟨p, hp, hw, hc⟩ := h v (unit_mass hv)
  refine ⟨p, hp, hw.trans (unit_kinetic _), ?_⟩
  intro t ht
  rw [← integrated hk hv ht, hc t ht]

end Kasumi.Thermal.Operator
#print axioms Kasumi.Thermal.Operator.transfer
#print axioms Kasumi.Thermal.Operator.inner_dot
#print axioms Kasumi.Thermal.Operator.symmetric
#print axioms Kasumi.Thermal.Operator.nonnegative_form
#print axioms Kasumi.Thermal.Operator.eigensystem
#print axioms Kasumi.Thermal.Operator.decay
#print axioms Kasumi.Thermal.Operator.mode
#print axioms Kasumi.Thermal.Operator.transformed
#print axioms Kasumi.Thermal.Operator.sum_weight
#print axioms Kasumi.Thermal.Operator.weight_drop
#print axioms Kasumi.Thermal.Operator.heating
#print axioms Kasumi.Thermal.Operator.mass_integrated
#print axioms Kasumi.Thermal.Operator.mass_spectral
#print axioms Kasumi.Thermal.Operator.unit_mass
#print axioms Kasumi.Thermal.Operator.unit_kinetic
#print axioms Kasumi.Thermal.Operator.integrated
#print axioms Kasumi.Thermal.Operator.spectral
