import ThermalModes

/-! Side observations can include whole space-time histories. The unknown
signs of the initial transverse phase velocities are not supplied. -/
noncomputable section
namespace Kasumi.Thermal
open Continuum (D X last3 keep)
open Finset PhaseAffine EulerRay
open StiffPhase (EOS)
attribute [local simp] last3
variable {I : Type*}

structure Readout (I : Type*) where
  initialData : X → Phase I → ℝ × ℝ × ℝ × ℝ
  energy : ℝ → X → Phase I → ℝ
  tracer : ℝ → X → NormalTrace.State D
  momentum : ℝ → X → D → ℝ
  increments : ℝ → X → X → Phase I → D → ℝ

variable [Fintype I]

def read (g : Phase I → EOS) (u : Fluid (Phase I)) : Readout I where
  initialData x i := ((u 0 x i).ρ, (u 0 x i).p, temp g (u 0 x) i, PhaseDrag.sq (vel (u 0 x)) i)
  energy t x i := FrontHeat.E (g i) (u (max t 0) x i)
  tracer t x := u (max t 0) x none
  momentum t x a := ∑ i, (u (max t 0) x i).ρ * (u (max t 0) x i).v a
  increments t x y i a := (u (max t 0) x i).v a - (u (max t 0) y i).v a

theorem total_momentum (L : I → ℝ) (g : Phase I → EOS) (b : ℝ)
    (a c : MatrixOf I) (t : ℝ) (x : X) (d : D) :
    (read g (flow g b (drift L a c))).momentum t x d =
      ∑ _i : Phase I, ![baseFlow b x,0,0] d := by
  have h (t : ℝ) : ∑ i, drift L a c t i = 0 := by
    simp only [drift,sumWave,sum_add_distrib,wave_sum,add_zero]
  fin_cases d <;> simp [read,flow,parcel,h,-Fintype.sum_option]

theorem visible (L : I → ℝ) (g : Phase I → EOS) (b : ℝ) (a c : MatrixOf I)
    (hs : Shear k (drift L a c)) :
    read g (flow g b (drift L a c)) =
      ⟨fun x i => (1, ((g i).γ-1) * keep (2-sumWave a c i^2/2),
          ((g i).γ-1)*keep (2-sumWave a c i^2/2)/((g i).γ-1)/(g i).cv,
          baseFlow b x^2+sumWave a c i^2),
        fun _ x i => 2 + (g i).pInf + (g i).q + baseFlow b x^2/2,
        fun _ x => parcel (g none) (baseFlow b x) 0,
        fun _ x d => ∑ _i : Phase I, ![baseFlow b x,0,0] d,
        fun _ x y _ d => ![baseFlow b x - baseFlow b y,0,0] d⟩ := by
  have hm := funext fun t => funext fun x => funext fun d => total_momentum L g b a c t x d
  unfold read at hm ⊢
  simp only at hm
  congr 1
  · funext x i
    simp [flow,parcel,initial,temp,PhaseDrag.sq,vel,Fin.sum_univ_three]
  · funext t x i
    exact stationary _ _ (hs.bounded _ (le_max_right _ _) i)
  · funext t x
    simp [flow,drift,sumWave,wave]
  · funext t x y i d
    fin_cases d <;> simp [flow,parcel]

def transport (p q : I → ℝ) (j : I × I) := Real.sqrt (p j.1 * q j.2 / 2)

theorem marginals {p q : I → ℝ} (hp : Prob p) (hq : Prob q) :
    weights (transport p q) 0 = p ∧ weights 0 (transport p q) = q := by
  have ht (i j : I) : transport p q (i,j)^2 = p i * q j / 2 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (hp.1 i) (hq.1 j)) (by norm_num))
  constructor <;> funext i
  · simp only [weights,ht,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),add_zero,
      mul_div_cancel₀ _ (two_ne_zero' ℝ),← mul_sum,hq.2,mul_one]
  · simp only [weights,ht,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),zero_add,
      mul_div_cancel₀ _ (two_ne_zero' ℝ),← sum_mul,hp.2,one_mul]

omit [Fintype I] in
theorem signs (a : MatrixOf I) (i : Phase I) :
    sumWave a 0 i ^ 2 = sumWave 0 a i ^ 2 := by
  rcases i with _ | ⟨j,x,y⟩
  · rfl
  cases x <;> cases y <;> simp [sumWave,wave]

variable {L : I → ℝ} {k : Graph I} {g : Phase I → EOS} {M : ℝ}

theorem realizes_signal (hk : Design L k) (g : Phase I → EOS) (M : ℝ)
    {a c : MatrixOf I} (x : X) {t : ℝ} (ht : 0 ≤ t) :
    cumulative k (flow g (lab g M) (drift L a c)) x t = signal L (weights a c) t := by
  rw [drops hk.law (layout _ _ _) (propagation hk a c) x ht,initial,signal_identity]

theorem twins (hk : Design L k) (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M)
    {p q : I → ℝ} (hp : Prob p) (hq : Prob q) :
    ∃ u v, Realized g M k u ∧ Realized g M k v ∧ read g u = read g v ∧
      (∀ x t, 0 ≤ t → cumulative k u x t = signal L p t) ∧
      (∀ x t, 0 ≤ t → cumulative k v x t = signal L q t) := by
  obtain ⟨ha,hc'⟩ := marginals hp hq
  let a := transport p q
  have h1 : Prob (weights a 0) := ha.symm ▸ hp
  have h2 : Prob (weights 0 a) := hc'.symm ▸ hq
  refine ⟨_,_,realize hk hc hM h1,realize hk hc hM h2,?_,?_,?_⟩
  · rw [visible L g _ _ _ (bounded hk h1),visible L g _ _ _ (bounded hk h2)]
    simp only [signs]
  · intro x t ht
    rw [realizes_signal hk g M (a:=a) (c:=0) x ht,ha]
  · intro x t ht
    rw [realizes_signal hk g M (a:=0) (c:=a) x ht,hc']

end Kasumi.Thermal
#print axioms Kasumi.Thermal.total_momentum
#print axioms Kasumi.Thermal.visible
#print axioms Kasumi.Thermal.marginals
#print axioms Kasumi.Thermal.signs
#print axioms Kasumi.Thermal.realizes_signal
#print axioms Kasumi.Thermal.twins
