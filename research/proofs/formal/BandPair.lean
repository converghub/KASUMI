import BandSchur

/-! Shift the two factors without a condition on the rank of either factor. -/
noncomputable section
namespace Kasumi.BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {m l : V →ₗ[ℝ] ℝ} {e z : V} {A K H : V →ₗ[ℝ] V}
variable {S C L : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {η : V →ₗ[ℝ] ℝ} {σ : ℝ}
variable {F : W →ₗ[ℝ] V} {G : V →ₗ[ℝ] W}

def pair (F : W →ₗ[ℝ] V) (G : V →ₗ[ℝ] W) : W →ₗ[ℝ] W := LinearMap.id + G.comp F

theorem expand (F : W →ₗ[ℝ] V) (G : V →ₗ[ℝ] W) (y : W) :
    pair F G y = y + G (F y) := rfl

theorem swap (F : W →ₗ[ℝ] V) (G : V →ₗ[ℝ] W) (y : W) :
    F (pair F G y)=pair G F (F y) := by rw [expand,expand,map_add]

theorem swap_map (F : W →ₗ[ℝ] V) (G : V →ₗ[ℝ] W) :
    F.comp (pair F G)=(pair G F).comp F := LinearMap.ext (swap F G)

theorem other_injective (h : Function.Injective (pair F G)) :
    Function.Injective (pair G F) := by
  intro u v he
  have h' := congrArg G he
  rw [swap,swap] at h'
  rw [expand,expand,h h'] at he
  exact add_right_cancel he

theorem paired_iff : Function.Injective (pair F G) ↔ Function.Injective (pair G F) :=
  ⟨other_injective,other_injective⟩

theorem kills (hr : ∀ q, project m z (A q) = 0 → ∃ t : ℝ, q=t•e)
    (hη : η e ≠ 0) (hm : m z ≠ 0) (hb : Base A L m z) (hc : ∀ v, η (L v)=0) :
    L z=0 := by
  obtain ⟨t,ht⟩ := hr _ ((hb z).trans (project_zero hm))
  have hh := hc z
  rw [ht,map_smul,smul_eq_mul] at hh
  rw [ht,(mul_eq_zero.mp hh).resolve_right hη,zero_smul]

theorem ignores (hz : L z=0) (m : V →ₗ[ℝ] ℝ) (q : V) :
    L (project m z q)=L q := by simp [project,hz]

theorem paired (hz : L z=0) (m : V →ₗ[ℝ] ℝ) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) :
    schur L D T = pair ((project m z).comp D) (T.comp L) := by
  ext y
  simp only [schur,pair,LinearMap.add_apply,LinearMap.comp_apply,ignores hz]

theorem one_more {r d : W} (hd : F (r-pair F G d)=0) :
    pair F G (d+(r-pair F G d))=r := by
  rw [map_add,expand F G (r-_),hd,map_zero,add_zero]; abel

theorem unchanged_state (hz : L z=0) {y d : W} (hd : ((project m z).comp D) d=0) (b : V) :
    state L D b (y+d) = state L D b y := by
  have hw := congrArg L hd
  rw [LinearMap.comp_apply,ignores hz,map_zero] at hw
  rw [state,state,map_add,map_sub,map_add,hw,add_zero,map_sub]

end Kasumi.BandGauge
#print axioms Kasumi.BandGauge.expand
#print axioms Kasumi.BandGauge.swap
#print axioms Kasumi.BandGauge.swap_map
#print axioms Kasumi.BandGauge.other_injective
#print axioms Kasumi.BandGauge.paired_iff
#print axioms Kasumi.BandGauge.kills
#print axioms Kasumi.BandGauge.ignores
#print axioms Kasumi.BandGauge.paired
#print axioms Kasumi.BandGauge.one_more
#print axioms Kasumi.BandGauge.unchanged_state
