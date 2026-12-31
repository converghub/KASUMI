import ImpactArmourScale

/-! Compactness turns a pointwise test on the zero set of a nonnegative
penalty into a single finite weight and a uniform positive margin.
Only the two scalar extrema on the normalized parameter set are used. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled Finset PhaseAffine CrystalStability

variable {X : Type*} [TopologicalSpace X]

theorem compact_penalty {s : Set X} (hs : IsCompact s) {A B : X → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hn : ∀ x ∈ s, 0 ≤ B x)
    (hz : ∀ x ∈ s, B x = 0 → 0 < A x) :
    ∃ w m : ℝ, 0 < w ∧ 0 < m ∧ ∀ x ∈ s, m ≤ A x + w * B x := by
  have h (x : X) (hx : x ∈ s) : 0 < max (A x) 0 + B x := by
    rcases (hn x hx).eq_or_lt with he | he
    · exact add_pos_of_pos_of_nonneg ((hz x hx he.symm).trans_le (le_max_left _ _)) he.le
    exact add_pos_of_nonneg_of_pos (le_max_right _ _) he
  obtain ⟨m,hm,hl⟩ := hs.exists_forall_le'
    ((ha.max continuous_const).add hb).continuousOn h
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn ha.continuousOn
  have hp : 0 ≤ |C| / m := by positivity
  refine ⟨1 + |C|/m,m,by positivity,hm,fun x hx => ?_⟩
  have he : m ≤ max (A x) 0 + B x := hl x hx
  rcases le_total 0 (A x) with h₁ | h₁
  · rw [max_eq_left h₁] at he
    linarith only [he,mul_nonneg hp (hn x hx)]
  rw [max_eq_right h₁,zero_add] at he
  have h₂ : -A x ≤ |C| := by
    rw [←Real.norm_eq_abs]
    exact (neg_le_abs (A x)).trans ((hC x hx).trans (le_abs_self C))
  have h₃ := mul_le_mul_of_nonneg_left he hp
  rw [div_mul_cancel₀ _ hm.ne'] at h₃
  linarith only [he,h₂,h₃]

theorem volume_rate (J G : ℝ) (a b : Vec) :
    jacRate (tilt J G) a b = a 0 * b 0 + J * (a 1 * (b 1 - G*b 2) + a 2 * b 2) := by
  simp [jacRate,contract,outer,Solid.cofactor,Matrix.adjugate_fin_three,tilt,Fin.sum_univ_three]
  ring

theorem forms_continuous {k K J G : X → ℝ} {a b : X → Vec}
    (hk : Continuous k) (hK : Continuous K) (hJ : Continuous J) (hG : Continuous G)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => bare (k x) (K x) (J x) (G x) (a x) (b x)) ∧
    Continuous (fun x => penalty (k x) (J x) (G x) (a x) (b x)) := by
  have hL : Continuous (fun x => jacRate (tilt (J x) (G x)) (a x) (b x)) := by
    simp only [volume_rate]
    fun_prop
  have hp (i : Axis) : Continuous (fun x => pulled (tilt (J x) (G x)) (a x) i) := by
    fin_cases i <;> simp [pulled,tilt,Fin.sum_univ_three] <;> fun_prop
  have hc (i j : Axis) :
      Continuous (fun x => crossRate (tilt (J x) (G x)) (a x) (b x) i j) :=
    ((hp i).mul ((continuous_apply j).comp hb)).add ((hp j).mul ((continuous_apply i).comp hb))
  have hH := hc 1 2
  have ht (i j : Axis) : Continuous (fun x => tangent (J x) (G x) (a x) (b x) i j) := by
    delta tangent
    simp only [Pi.sub_apply]
    apply (hc i j).sub
    fin_cases i <;> fin_cases j <;> simp [targetRate] <;> fun_prop
  constructor
  · simp only [bare,dot,Fin.sum_univ_three]
    fun_prop
  apply hk.mul
  exact continuous_finset_sum univ fun i _ =>
    continuous_finset_sum univ fun j _ => (ht i j).mul (ht i j)

theorem form_mono {w v k K L J G : ℝ} (hw : w ≤ v) (hk : 0 ≤ k) (hK : K ≤ L) (a b : Vec) :
    form w k K J G a b ≤ form v k L J G a b :=
  add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hK (sq_nonneg _)))
    (mul_le_mul_of_nonneg_right hw (penalty_nonneg hk _ _ _ _))

/-- Stiffness, a lower bound on the bulk modulus, stretch and shear may
all vary continuously on the same compact set. Larger volume curvatures
or larger reinforcement weights preserve the same coercivity constant. -/
theorem compact_coercive {s : Set X} (hs : IsCompact s) {k K J G : X → ℝ}
    (hk : Continuous k) (hK : Continuous K) (hJ : Continuous J) (hG : Continuous G)
    (hp : ∀ x ∈ s, 0 < k x ∧ 0 < K x ∧ 0 < J x) :
    ∃ w m : ℝ, 0 < w ∧ 0 < m ∧ ∀ x ∈ s, ∀ v ≥ w, ∀ L ≥ K x, ∀ a b : Vec,
      m * (dot a a * dot b b) ≤ form v (k x) L (J x) (G x) a b := by
  let S := s ×ˢ directions ×ˢ directions
  have hc : IsCompact S := hs.prod (directions_compact.prod directions_compact)
  have hx : Continuous (fun p : X × Vec × Vec => p.1) := continuous_fst
  have ha : Continuous (fun p : X × Vec × Vec => p.2.1) := continuous_snd.fst
  have hb : Continuous (fun p : X × Vec × Vec => p.2.2) := continuous_snd.snd
  obtain ⟨h₁,h₂⟩ := forms_continuous (hk.comp hx) (hK.comp hx) (hJ.comp hx) (hG.comp hx) ha hb
  obtain ⟨w,m,hw,hm,hu⟩ := compact_penalty hc h₁ h₂
    (fun p h => penalty_nonneg (hp p.1 h.1).1.le _ _ _ _)
    (fun p h => kernel_positive (hp p.1 h.1).1 (hp p.1 h.1).2.1 (hp p.1 h.1).2.2
      (direction_ne h.2.1) (direction_ne h.2.2))
  refine ⟨w,m,hw,hm,fun x hx' v hv L hL => extend_bound ?_⟩
  intro a ha' b hb'
  exact (hu (x,a,b) ⟨hx',ha',hb'⟩).trans (form_mono hv (hp x hx').1.le hL a b)

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.compact_penalty
#print axioms Kasumi.Impact.Atlas.Rail.Armour.volume_rate
#print axioms Kasumi.Impact.Atlas.Rail.Armour.forms_continuous
#print axioms Kasumi.Impact.Atlas.Rail.Armour.form_mono
#print axioms Kasumi.Impact.Atlas.Rail.Armour.compact_coercive
