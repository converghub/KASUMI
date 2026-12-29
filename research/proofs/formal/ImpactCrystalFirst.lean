import ImpactCrystalJump

/-! First-family shock ordering for the seven material conservation
laws, with arbitrary vector polarizations. The outgoing side has one
simple longitudinal speed below the shock, and all other speeds on
either side exceed the shock speed. Repeated shear speeds are allowed. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

def FirstLax (A : Crystal) (ν v : Vec) (u : Caloric) (d a b : ℝ) : Prop :=
  let L := -impedance A d
  let lead := -sound A d
  PlaneJump A ν v u d a b L ∧ lead < L ∧
  ∀ x,
    let l := (crystal A ν v 0).v x
    let r := (crystal A ν v d).v x
    (∀ wave, PlaneSpeed A ν u wave (offset ν 0) l a → L < wave) ∧
    PlaneSpeed A ν u lead (offset ν d) r b ∧
    (∀ wave, PlaneSpeed A ν u wave (offset ν d) r b → wave = lead ∨ L < wave) ∧
    ∀ f g t, PlaneKernel A ν u lead (offset ν d) r b f g t →
      t = 0 ∧ (∀ i, f i = dot ν f * ν i) ∧ (∀ i, g i = -lead * f i)

variable (A : Crystal) {ν : Vec} (v : Vec) {d : ℝ}

theorem transverse_threshold (d : ℝ) :
    shearSpeed A < impedance A d ↔ A.μ < A.K + A.B*d^2 := by
  rw [←shear_speed_sq A,←impedance_sq A d]
  have ht := shear_speed_pos A
  have hm := impedance_pos A d
  constructor
  · intro h
    linarith only [mul_pos (sub_pos.mpr h) (add_pos hm ht)]
  intro h
  exact lt_of_not_ge fun h' =>
    (not_le.mpr h) (pow_le_pow_left₀ hm.le h' 2)

theorem first_polarization (hn : dot ν ν = 1) (hd : 0 < d) (hs : shearSpeed A < impedance A d)
    (z : ℝ) {f g : Vec} {t : ℝ}
    (h : PlaneKernel A ν (modified A d z) (-sound A d) (offset ν d) v
      (entropyAt A d z d) f g t) :
    t = 0 ∧ (∀ i, f i = dot ν f * ν i) ∧ (∀ i, g i = -(-sound A d) * f i) := by
  obtain ⟨hk,hm,he⟩ := (kernel_iff hn (trace_gibbs A hd z (Or.inr rfl))
    (temperature_pos A d) _ _ _ _ _).mp h
  have hl := hs.trans (compressive A hd).2
  have ht : A.μ < sound A d ^ 2 := by
    rw [←shear_speed_sq A]
    linarith only [mul_pos (sub_pos.mpr hl) (add_pos (sound_pos A d) (shear_speed_pos A))]
  simp only [neg_sq] at hm
  exact ⟨he.resolve_left (neg_lt_zero.mpr (sound_pos A d)).ne,
    longitudinal_polarization ht.ne hm,hk⟩

theorem first_lax_iff (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1) (z : ℝ) :
    FirstLax A ν v (modified A d z) d (specificEntropy A 0) (specificEntropy A d - z) ↔
      A.μ < A.K + A.B * d^2 := by
  rw [←transverse_threshold]
  constructor
  · intro h
    have he := (plane_spectrum hn A hd z (Or.inl rfl)
      ((crystal A ν v 0).v 0) (-shearSpeed A)).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rw [(entropy_ends A hd z).1] at he
    exact neg_lt_neg_iff.mp ((h.2.2 0).1 _ he)
  intro hs
  obtain ⟨hl,hr⟩ := compressive A hd
  have hm := impedance_pos A d
  have ht := shear_speed_pos A
  have h₀ := sound_pos A 0
  have h₁ := sound_pos A d
  refine ⟨plane_jump A v hn hd hu z,neg_lt_neg hr,fun x => ?_⟩
  rw [←(entropy_ends A hd z).1,←(entropy_ends A hd z).2]
  refine ⟨fun L h => ?_,?_,fun L h => ?_,fun _ _ _ h => first_polarization A _ hn hd hs z h⟩
  · rcases (plane_spectrum hn A hd z (Or.inl rfl) _ L).mp h with rfl|rfl|rfl|rfl|rfl <;>
      linarith only [hl,hs,hm,ht,h₀]
  · exact (plane_spectrum hn A hd z (Or.inr rfl) _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  rcases (plane_spectrum hn A hd z (Or.inr rfl) _ L).mp h with rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (neg_lt_zero.mpr hm)
  · exact Or.inr ((neg_lt_zero.mpr hm).trans h₁)
  · exact Or.inl rfl
  · exact Or.inr ((neg_lt_zero.mpr hm).trans ht)
  exact Or.inr (neg_lt_neg hs)

theorem soft_shear (hk : A.μ ≤ A.K) (hd : 0 < d) : A.μ < A.K + A.B * d^2 :=
  hk.trans_lt (lt_add_of_pos_right _ (mul_pos A.stiffening (sq_pos_of_pos hd)))

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.transverse_threshold
#print axioms Kasumi.Impact.CrystalStability.first_polarization
#print axioms Kasumi.Impact.CrystalStability.first_lax_iff
#print axioms Kasumi.Impact.CrystalStability.soft_shear
