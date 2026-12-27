import BandLift

/-! Total residual and shape residual are measured independently.
The decomposition holds even with an inexact reference inverse. -/
noncomputable section
namespace Kasumi.BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {m l : V →ₗ[ℝ] ℝ} {e z : V} {A K H : V →ₗ[ℝ] V}
variable {S C L : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {η : V →ₗ[ℝ] ℝ} {σ : ℝ}

def Split (S C A : V →ₗ[ℝ] V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) : Prop :=
  ∀ q, S (C q) = A q + D (T q)

def TotalLaw (m : V →ₗ[ℝ] ℝ) (S C : V →ₗ[ℝ] V) (σ : ℝ) (η : V →ₗ[ℝ] ℝ) : Prop :=
  ∀ q, m (S (C q)) = σ * η q

def residual (S C : V →ₗ[ℝ] V) (b e : V) (c : ℝ) (q : V) :=
  S (C q+c•e)-b

def load (S : V →ₗ[ℝ] V) (b e : V) (c : ℝ) := b-c•S e

theorem shifted (S C : V →ₗ[ℝ] V) (b e : V) (c : ℝ) (q : V) :
    residual S C b e c q = S (C q) - load S b e c := by
  simp only [residual,load,map_add,map_smul]; abel

theorem split_error (hs : Split S C A D T) (b e : V) (c : ℝ) (q : V) (y : W) :
    residual S C b e c q = A q - (load S b e c-D y) + D (T q-y) := by
  rw [shifted,hs q,map_sub]; abel

theorem ledger (hs : Split S C A D T) (b e z : V) (m : V →ₗ[ℝ] ℝ)
    (c : ℝ) (q : V) (y : W) :
    residual S C b e c q =
      project m z (A q - (load S b e c-D y)) + project m z (D (T q-y))
        + (m (residual S C b e c q)/m z) • z := by
  rw [← map_add,← split_error hs]
  exact decompose m z _

theorem centered_residual (ht : TotalLaw m S C σ η) {b e : V} {c : ℝ}
    (h0 : m (load S b e c)=0) {q : V} (hq : η q=0) : m (residual S C b e c q)=0 := by
  rw [shifted,map_sub,ht q,hq,h0,mul_zero,sub_zero]

theorem choose_shift (hs : m (S e)≠0) (b : V) :
    m (load S b e (m b/m (S e)))=0 := by
  simp [load,div_mul_cancel₀ _ hs]

theorem zero_shift (S : V →ₗ[ℝ] V) {b : V} (hb : m b=0) (e : V) :
    m (load S b e 0)=0 := by simp [load,hb]

theorem no_shift_works {b : V} (hb : m b≠0) (he : m (S e)=0) (c : ℝ) :
    m (load S b e c)≠0 := by simp [load,he,hb]

end Kasumi.BandGauge
#print axioms Kasumi.BandGauge.shifted
#print axioms Kasumi.BandGauge.split_error
#print axioms Kasumi.BandGauge.ledger
#print axioms Kasumi.BandGauge.centered_residual
#print axioms Kasumi.BandGauge.choose_shift
#print axioms Kasumi.BandGauge.zero_shift
#print axioms Kasumi.BandGauge.no_shift_works
