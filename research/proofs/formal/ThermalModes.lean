import ThermalGraph
import ThermalRigidity
import ThermalWeak

/-! A whole 2 n²-dimensional space of initial slips, with a fixed positive
graph. The calorimeter integrates the drag source of the PDE. The upper
bound only restricts the initial slip and velocity geometry, never the
pressure or a decay curve. -/
noncomputable section
namespace Kasumi.Thermal
open PhaseDrag PhaseAffine Finset EulerRay
open Continuum (X D last3)
open StiffPhase (EOS)
attribute [local simp] last3

abbrev Phase (I : Type*) := Node (I × I)
abbrev MatrixOf (I : Type*) := I × I → ℝ
abbrev Graph (I : Type*) := Phase I → Phase I → ℝ
variable {I : Type*}

def frequency (L : I → ℝ) (s : Bool) (j : I × I) := if s then L j.2 else L j.1
def atten (L : I → ℝ) (s : Bool) (a : MatrixOf I) (t : ℝ) (j : I × I) :=
  a j * Real.exp (-frequency L s j * t)
def sumWave (a c : MatrixOf I) (i : Phase I) := wave false a i + wave true c i
def drift (L : I → ℝ) (a c : MatrixOf I) (t : ℝ) :=
  sumWave (atten L false a t) (atten L true c t)
def lab (g : Phase I → EOS) (M : ℝ) := M * speed (g none)

theorem initial (L : I → ℝ) (a c : MatrixOf I) : drift L a c 0 = sumWave a c := by
  have he (s : Bool) (w : MatrixOf I) : atten L s w 0 = w := by
    funext j
    simp [atten]
  rw [drift,he,he]

variable [Fintype I] {L : I → ℝ} {k : Graph I} {a c : MatrixOf I}

structure Design (L : I → ℝ) (k : Graph I) : Prop where
  positive : ∀ i, 0 < L i
  law : Law k
  complete : ∀ i j, 0 < k i j
  modes : ∀ s w, lap k (wave s w) = wave s (fun j => frequency L s j * w j)

theorem design (L : I → ℝ) (h : ∀ i, 0 < L i) : ∃ k, Design L k := by
  obtain ⟨k,hk,hp,hm⟩ := graph (fun j : I × I => L j.1) (fun j => L j.2)
    (fun j => h j.1) (fun j => h j.2)
  exact ⟨k,h,hk,hp,hm⟩

def weights (a c : MatrixOf I) (i : I) :=
  ∑ j, 2 * (a (i,j)^2 + c (j,i)^2)

theorem nonneg (a c : MatrixOf I) (i : I) : 0 ≤ weights a c i :=
  sum_nonneg fun _ _ => by positivity

theorem superpose (a c : MatrixOf I) :
    transverse (sumWave a c) = ∑ i, weights a c i := by
  have ho : (∑ i, wave false a i * wave true c i) = 0 := by
    rw [Fintype.sum_option, wave, zero_mul, zero_add, Fintype.sum_prod_type]
    refine sum_eq_zero fun j _ => ?_
    simp [Fintype.sum_prod_type,Fintype.sum_bool,wave]
  have h : (∑ i, sumWave a c i ^ 2) = (∑ i, wave false a i ^ 2) +
      2 * (∑ i, wave false a i * wave true c i) + ∑ i, wave true c i ^ 2 := by
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold sumWave
    ring
  rw [transverse,h,ho,wave_sq,wave_sq,Fintype.sum_prod_type,Fintype.sum_prod_type,
    sum_comm (f := fun i j => c (i,j)^2)]
  simp only [weights,←mul_sum,sum_add_distrib]
  ring

theorem atten_weights (L : I → ℝ) (a c : MatrixOf I) (t : ℝ) (i : I) :
    weights (atten L false a t) (atten L true c t) i =
      weights a c i * Real.exp (-2*L i*t) := by
  rw [weights,weights,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have e : Real.exp (-2*L i*t) = Real.exp (-L i*t)^2 := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  rw [e]
  simp [atten,frequency]
  ring

theorem remaining (L : I → ℝ) (a c : MatrixOf I) (t : ℝ) :
    transverse (drift L a c t) = ∑ i, weights a c i * Real.exp (-2*L i*t) := by
  simp only [drift,superpose,atten_weights]

theorem mode_ode (hk : Design L k) (s : Bool) (a : MatrixOf I) :
    Evolves k (fun t => wave s (atten L s a t)) := by
  intro t _ i
  have hd (j : I × I) : HasDerivAt (fun x => atten L s a x j)
      (-(frequency L s j * atten L s a t j)) t := by
    unfold atten
    convert (((hasDerivAt_id' t).const_mul (-frequency L s j)).exp.const_mul (a j)) using 1
    ring
  rw [hk.modes]
  have hw := wave_deriv (w:=atten L s a) hd s i
  convert hw using 1
  rcases i with _|⟨j,x,y⟩ <;> simp [wave]

theorem propagation (hk : Design L k) (a c : MatrixOf I) : Evolves k (drift L a c) := by
  intro t ht i
  convert (mode_ode hk false a t ht i).add (mode_ode hk true c t ht i) using 1
  simp only [drift,sumWave,lap,←neg_add,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  ring

theorem bounded (hk : Design L k) (hw : Prob (weights a c)) : Shear k (drift L a c) := by
  refine ⟨?_,propagation hk a c⟩
  intro t ht i
  have h : ∑ j, weights (atten L false a t) (atten L true c t) j ≤ 1 := by
    rw [←hw.2]
    refine sum_le_sum fun j _ => ?_
    rw [atten_weights]
    exact mul_le_of_le_one_right (hw.1 j) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hk.positive j]) ht))
  rcases i with _ | ⟨⟨u,v⟩,x,y⟩
  · simp [drift,sumWave,wave]
  let p := atten L false a t
  let q := atten L true c t
  have hq : 2 * (p (u,v)^2 + q (u,v)^2) ≤ 1 := by
    have hs : (∑ j, weights p q j) =
        ∑ j : I × I, 2*(p j^2+q j^2) := by
      rw [Fintype.sum_prod_type]
      simp only [weights,mul_add,sum_add_distrib]
      rw [sum_comm (f:= fun i j => 2 * q (j,i)^2)]
    apply le_trans _ h
    change _ ≤ ∑ j, weights p q j
    rw [hs]
    exact single_le_sum (f:=fun j => 2*(p j^2+q j^2)) (fun _ _ => by positivity)
      (mem_univ (u,v))
  change sumWave p q (some ((u,v),x,y)) ^ 2 ≤ 1
  cases x <;> cases y <;> simp only [sumWave,wave,Bool.false_eq_true,if_false,if_true,one_mul,neg_mul] <;>
    nlinarith [sq_nonneg (p (u,v)-q (u,v)),sq_nonneg (p (u,v)+q (u,v))]

def Trial (g : Phase I → EOS) (M : ℝ) (k : Graph I) (u : Fluid (Phase I)) :=
  PDE g k u ∧ ∃ z a c, Layout (lab g M) z u ∧ z 0 = sumWave a c ∧ Prob (weights a c)

theorem strict_entropy (hk : Design L k) (g : Phase I → EOS) (b t : ℝ) (x : X)
    (hw : Prob (weights a c)) :
    0 < ∑ i, ContinuumEntropy.production g (flow g b (drift L a c) t x) k k i := by
  have ht : 0 < transverse (drift L a c t) := by
    rw [remaining]
    obtain ⟨i,hi⟩ : ∃ i, 0 < weights a c i := by
      by_contra! h
      have := sum_nonpos (s:=univ) (fun i _ => h i)
      linarith [hw.2]
    exact sum_pos' (fun j _ => mul_nonneg (hw.1 j) (Real.exp_pos _).le)
      ⟨i,mem_univ _,mul_pos hi (Real.exp_pos _)⟩
  refine lt_of_le_of_ne (ContinuumEntropy.nonneg _ _ hk.law hk.law) ?_
  intro he
  have hf := ((ContinuumEntropy.zero_iff _ _ hk.law hk.law).mp he.symm).1
  have hz (i) : drift L a c t i = 0 := by
    have hv := congrFun (hf i none (hk.complete i none)) 1
    simpa [flow,parcel,drift,sumWave,wave] using hv
  simp [transverse,hz] at ht

def Realized (g : Phase I → EOS) (M : ℝ) (k : Graph I) (u : Fluid (Phase I)) :=
  Trial g M k u ∧ Distribution.Weak g k u ∧
    (∀ t, 0 ≤ t → machNo (g none) (u t 0 none) = M) ∧
    (∀ t, 0 ≤ t → ∀ i, spin u t 0 i = 1) ∧
    (∀ t, 0 ≤ t → ∀ x, 0 < ∑ i, ContinuumEntropy.production g (u t x) k k i)

theorem realize (hk : Design L k) {g : Phase I → EOS} (hc : ∀ i, (g i).cv = 1)
    {M : ℝ} (hM : 0 ≤ M) (hw : Prob (weights a c)) :
    Realized g M k (flow g (lab g M) (drift L a c)) := by
  have hs := bounded hk hw
  have he {t : ℝ} (ht : 0 ≤ t) := classical hc hk.law (lab g M) hs ht
  refine ⟨⟨fun t ht x => ⟨_,he ht x⟩,_,a,c,layout _ _ _,initial _ _ _,hw⟩,
    Distribution.weak hc hk.law _ hs,?_,?_,?_⟩
  · intro t _
    exact mach g hM _ none t (by simp [drift,sumWave,wave])
  · intro t _ i
    simp [vorticity]
  · intro t _ x
    exact strict_entropy hk g _ t x hw

theorem signal_identity (L : I → ℝ) (a c : MatrixOf I) (t : ℝ) :
    transverse (sumWave a c) - transverse (drift L a c t) = signal L (weights a c) t := by
  rw [superpose,remaining,signal,dot,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold response
  ring

theorem representation (hk : Design L k) {g : Phase I → EOS} {M : ℝ}
    {u : Fluid (Phase I)} (hu : Trial g M k u) :
    ∃ p, Prob p ∧ ∀ x t, 0 ≤ t → cumulative k u x t = signal L p t := by
  obtain ⟨h,z,a,c,hl,h0,hw⟩ := hu
  have hd := forced h hl
  refine ⟨weights a c,hw,?_⟩
  intro x t ht
  rw [drops hk.law hl hd x ht,unique hk.law hd (propagation hk a c)
    (h0.trans (initial _ _ _).symm) ht,h0,signal_identity]

end Kasumi.Thermal
#print axioms Kasumi.Thermal.initial
#print axioms Kasumi.Thermal.design
#print axioms Kasumi.Thermal.nonneg
#print axioms Kasumi.Thermal.superpose
#print axioms Kasumi.Thermal.atten_weights
#print axioms Kasumi.Thermal.remaining
#print axioms Kasumi.Thermal.mode_ode
#print axioms Kasumi.Thermal.propagation
#print axioms Kasumi.Thermal.bounded
#print axioms Kasumi.Thermal.strict_entropy
#print axioms Kasumi.Thermal.realize
#print axioms Kasumi.Thermal.signal_identity
#print axioms Kasumi.Thermal.representation
