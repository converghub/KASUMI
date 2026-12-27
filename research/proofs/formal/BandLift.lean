import BandGauge

/-! Use the constant of the scaled pressure. The total need only factor
as a scalar times a functional that stays nonzero on constants. -/
noncomputable section
namespace Kasumi.BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {m l : V →ₗ[ℝ] ℝ} {e z : V} {A K H : V →ₗ[ℝ] V}
variable {S C L : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {η : V →ₗ[ℝ] ℝ} {σ : ℝ}

def lift (H : V →ₗ[ℝ] V) (η : V →ₗ[ℝ] ℝ) (e : V) :=
  (project η e).comp H

theorem lift_eq (H : V →ₗ[ℝ] V) (η : V →ₗ[ℝ] ℝ) (e v : V) :
    lift H η e v = H v - (η (H v)/η e) • e := rfl

theorem centered (hη : η e ≠ 0) (H : V →ₗ[ℝ] V) (v : V) :
    η (lift H η e v)=0 := balanced hη _

theorem lift_base (hb : Base A H m z) (he : project m z (A e)=0)
    (η : V →ₗ[ℝ] ℝ) : Base A (lift H η e) m z := by
  intro v
  rw [lift_eq,map_sub,map_smul,map_sub,map_smul,he,smul_zero,sub_zero,hb v]

theorem lift_pin (hη : η e≠0) (K : V →ₗ[ℝ] V) (l : V →ₗ[ℝ] ℝ) :
    lift (pin K l e) η e = lift K η e := by
  ext v
  exact annihilate hη (K v) (l (K v))

theorem rigid (hs : ∀ q, project m z (A q) = 0 → ∃ t : ℝ, q=t•e)
    (hη : η e ≠ 0) (hb : Base A H m z) (hk : Base A K m z) :
    lift H η e = lift K η e := by
  ext v
  obtain ⟨t,ht⟩ := hs (H v-K v) (by rw [map_sub,map_sub,hb v,hk v,sub_self])
  change project η e (H v)=project η e (K v)
  rw [← sub_eq_zero, ← map_sub,ht,map_smul,project_zero hη,smul_zero]

theorem rigid_invertible (hj : Function.Injective A) (m : V →ₗ[ℝ] ℝ) (e q : V)
    (hp : project m (A e) (A q)=0) : ∃ t : ℝ, q=t•e := by
  refine ⟨m (A q)/m (A e),hj ?_⟩
  rw [map_smul]
  exact sub_eq_zero.mp hp

theorem normalize (hσ : σ≠0) (η : V →ₗ[ℝ] ℝ) (e : V) (K : V →ₗ[ℝ] V) :
    lift K (σ•η) e = lift K η e := by
  ext v
  simp only [lift_eq,LinearMap.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hσ]

theorem decompose (m : V →ₗ[ℝ] ℝ) (z v : V) :
    v = project m z v + (m v/m z) • z := by
  simp [project]

end Kasumi.BandGauge
#print axioms Kasumi.BandGauge.lift_eq
#print axioms Kasumi.BandGauge.centered
#print axioms Kasumi.BandGauge.lift_base
#print axioms Kasumi.BandGauge.lift_pin
#print axioms Kasumi.BandGauge.rigid
#print axioms Kasumi.BandGauge.rigid_invertible
#print axioms Kasumi.BandGauge.normalize
#print axioms Kasumi.BandGauge.decompose
