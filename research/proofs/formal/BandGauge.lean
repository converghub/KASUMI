import PressureWorkVectors

/-! The pressure reference functional l need not agree with the mean
induced by the column sums of A. Keep it distinct from the total m. -/
noncomputable section
namespace Kasumi.BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {m l : V →ₗ[ℝ] ℝ} {e z : V} {A K H : V →ₗ[ℝ] V}

def project (m : V →ₗ[ℝ] ℝ) (z : V) : V →ₗ[ℝ] V where
  toFun v := v - (m v / m z) • z
  map_add' v w := by simp only [map_add,add_div,add_smul]; abel
  map_smul' a v := by
    simp only [RingHom.id_apply,map_smul,smul_eq_mul,smul_sub,smul_smul]
    rw [mul_div_assoc]

def pin (K : V →ₗ[ℝ] V) (l : V →ₗ[ℝ] ℝ) (e : V) : V →ₗ[ℝ] V where
  toFun v := K v - l (K v) • e
  map_add' v w := by simp only [map_add,add_smul]; abel
  map_smul' a v := by simp [smul_sub,smul_smul]

theorem project_zero (hm : m z≠0) : project m z z=0 := by
  simp [project,div_self hm]

theorem balanced (hm : m z≠0) (v : V) : m (project m z v)=0 := by
  simp [project,div_mul_cancel₀ _ hm]

theorem unchanged {v : V} (h : m v=0) (z : V) : project m z v=v := by
  simp [project,h]

theorem idempotent (hm : m z≠0) (v : V) : project m z (project m z v)=project m z v :=
  unchanged (balanced hm v) z

theorem annihilate (hm : m z≠0) (v : V) (r : ℝ) :
    project m z (v-r•z)=project m z v := by
  rw [map_sub,map_smul,project_zero hm,smul_zero,sub_zero]

theorem pinned (hl : l e=1) (K : V →ₗ[ℝ] V) (v : V) : l (pin K l e v)=0 := by
  simp [pin,hl]

def Base (A H : V →ₗ[ℝ] V) (m : V →ₗ[ℝ] ℝ) (z : V) : Prop :=
  ∀ v, project m z (A (H v))=project m z v

theorem unprojected (hk : ∀ v, A (K v)=v) (l : V →ₗ[ℝ] ℝ) (e v : V) :
    A (pin K l e v)=v-l (K v)•A e := by
  change A (_-_)=_
  rw [map_sub,map_smul,hk]

theorem invertible (hk : ∀ v, A (K v)=v) (hm : m (A e)≠0) (l : V →ₗ[ℝ] ℝ) :
    Base A (pin K l e) m (A e) := by
  intro v
  rw [unprojected hk,annihilate hm]

theorem singular (hk : ∀ v, A (K v)=project m z v) (he : A e=0)
    (hm : m z≠0) (l : V →ₗ[ℝ] ℝ) : Base A (pin K l e) m z := by
  intro v
  change project m z (A (K v-l (K v)•e))=_
  rw [map_sub A,map_smul,he,smul_zero,sub_zero,hk,idempotent hm]

end Kasumi.BandGauge
#print axioms Kasumi.BandGauge.project_zero
#print axioms Kasumi.BandGauge.balanced
#print axioms Kasumi.BandGauge.unchanged
#print axioms Kasumi.BandGauge.idempotent
#print axioms Kasumi.BandGauge.annihilate
#print axioms Kasumi.BandGauge.pinned
#print axioms Kasumi.BandGauge.unprojected
#print axioms Kasumi.BandGauge.invertible
#print axioms Kasumi.BandGauge.singular
