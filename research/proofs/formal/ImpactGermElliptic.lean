import ImpactGermFront
import ImpactCrystalElliptic

/-! All rank-one measurements, including those involving entropy,
are local. The elastic law can be arbitrary in the transfer statement.
For the crystal we verify strict positivity at both actual states. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine CrystalStability Filter
open scoped Topology ContDiff

variable {u v : Caloric} {τ s κ : ℝ} {F : Mat}

theorem line_germ (h : Agrees u v τ s) (a c : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Agrees u v (τ+t*a) (s+t*c) := by
  have he : ∀ᶠ p in 𝓝 (τ,s), Agrees u v p.1 p.2 := eventually_eventually_nhds.mpr h
  have hc : Tendsto (fun t : ℝ => (τ+t*a,s+t*c)) (𝓝 0) (𝓝 (τ,s)) := by
    simpa only [zero_mul,add_zero] using
      ((affine_rate τ a 0).continuousAt.prodMk (affine_rate s c 0).continuousAt).tendsto
  exact hc.eventually he

/-- κ is the specific volume in the reference configuration. -/
def rankEnergy (W : Mat → ℝ) (κ : ℝ) (u : Caloric) (F : Mat) (s : ℝ)
    (a b : Vec) (c t : ℝ) :=
  W (variation F a b t) + u.U (κ * jac (variation F a b t)) (s+t*c)

theorem rank_germ (h : Agrees u v (κ * jac F) s)
    (W : Mat → ℝ) (a b : Vec) (c : ℝ) :
    rankEnergy W κ v F s a b c =ᶠ[𝓝 (0:ℝ)] rankEnergy W κ u F s a b c := by
  filter_upwards [line_germ h (κ * jacRate F a b) c] with t ht
  rw [rankEnergy,rankEnergy,affine_jacobian,mul_add,mul_left_comm κ t,agrees_value ht]

theorem rank_second (h : Agrees u v (κ * jac F) s)
    (W : Mat → ℝ) (a b : Vec) (c : ℝ) :
    deriv (deriv (rankEnergy W κ v F s a b c)) 0 =
    deriv (deriv (rankEnergy W κ u F s a b c)) 0 :=
  (rank_germ h W a b c).deriv.deriv_eq

theorem rank_second_iff (h : Agrees u v (κ * jac F) s)
    (W : Mat → ℝ) (a b : Vec) (c m : ℝ) :
    HasDerivAt (deriv (rankEnergy W κ v F s a b c)) m 0 ↔
    HasDerivAt (deriv (rankEnergy W κ u F s a b c)) m 0 :=
  (rank_germ h W a b c).deriv.hasDerivAt_iff

variable (A : Crystal) {d δ : ℝ}

theorem full_second_eq (h : Agrees u v (jac F) s) (ν a b : Vec) (c : ℝ) :
    deriv (deriv (fullCurve A ν v F s a b c)) 0 =
    deriv (deriv (fullCurve A ν u F s a b c)) 0 := by
  have h' : Agrees u v (1 * jac F) s := by rwa [one_mul]
  have hh := rank_second h' (stored A ν) a b c
  unfold rankEnergy at hh
  unfold fullCurve
  simpa only [one_mul] using hh

theorem unshifted (d : ℝ) : modified A d 0 = thermalEOS A := by
  simp [modified,thermalEOS,shift]

theorem smooth_thermalEOS : Smooth (thermalEOS A) := by
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.exp p.2 + A.p * (1-p.1)) :=
    contDiff_snd.exp.add (contDiff_const.mul (contDiff_const.sub contDiff_fst))
  exact hc.contDiffOn

theorem warm_thermalEOS : Warm (thermalEOS A) := by
  intro τ s _
  change 0 < deriv (fun y => Real.exp y + A.p * (1-τ)) s
  rw [((Real.hasDerivAt_exp s).add_const _).deriv]
  exact Real.exp_pos _

def EllipticAt (A : Crystal) (ν : Vec) (v : Caloric) (F : Mat) (s : ℝ) : Prop :=
  ∀ a b c, (a ≠ 0 ∧ b ≠ 0) ∨ c ≠ 0 →
    0 < deriv (deriv (fullCurve A ν v F s a b c)) 0

theorem crystal_elliptic {ν : Vec} (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (hδ : δ = 0 ∨ δ = d)
    (he : Agrees (thermalEOS A) v (1-δ) (specificEntropy A δ)) :
    EllipticAt A ν v (squeeze ν δ) (specificEntropy A δ) := by
  have hz : |(0:ℝ)| ≤ window A d := by rw [abs_zero]; exact (window_pos A hd).le
  obtain ⟨hl,hr,_⟩ := traces_in_strip A hd hz
  have hs : Strip A d (1-δ) (specificEntropy A δ) := by
    rcases hδ with rfl|rfl
    · rwa [sub_zero]
    rwa [sub_zero] at hr
  have hf : Agrees (thermalEOS A) v (jac (squeeze ν δ)) (specificEntropy A δ) :=
    by rwa [squeeze_jac hn]
  intro a b c hne
  rw [full_second_eq A hf,←unshifted A d]
  exact strong A ν hd hu hz _ _ (squeeze_strain hn δ) (by rwa [squeeze_jac hn]) a b c hne

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.line_germ
#print axioms Kasumi.Impact.Interface.Germ.rank_germ
#print axioms Kasumi.Impact.Interface.Germ.rank_second
#print axioms Kasumi.Impact.Interface.Germ.rank_second_iff
#print axioms Kasumi.Impact.Interface.Germ.full_second_eq
#print axioms Kasumi.Impact.Interface.Germ.unshifted
#print axioms Kasumi.Impact.Interface.Germ.smooth_thermalEOS
#print axioms Kasumi.Impact.Interface.Germ.warm_thermalEOS
#print axioms Kasumi.Impact.Interface.Germ.crystal_elliptic
