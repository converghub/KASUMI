import FanKrylov

/-! In the projected family one step from the scaled weighted mean is both necessary and sufficient when the phase temperature contrast is nonzero. CG and full minimal-residual correction coincide with the unique nonlinear conservative endpoint. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

open WeightedGraph (pair op mean)
open FullKrylov (space grade Minimizes)
variable {δ c d : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ)
variable {U W R : Temp} {q : Cell}


theorem weighted_center (a : Range) (t δ c d : ℝ) :
    meanStart a t δ (profile c d)=(fun _ => c/scalar t δ) := by
  have hs := WeightedGraph.mass (weight_pos a)
  funext i
  rw [meanStart,mean,div_eq_iff hs.ne']
  norm_num [weight,Fin.sum_univ_three,j,rhs,mode,s,profile]
  ring

theorem starting_residual (a : Range) (t δ c d : ℝ) :
    rhs t δ (profile c d)-matrix a t δ (meanStart a t δ (profile c d))=
      fun i => mode i*d/scalar t δ := by
  rw [weighted_center,matrix,WeightedGraph.constant]
  funext i
  rw [Pi.sub_apply,rhs,profile]
  ring

variable (h : Stencil a t δ)
include h
theorem exact_mode (c d : ℝ) :
    matrix a t δ (stage a t δ c d none)=rhs t δ (profile c d) := by
  obtain ⟨hx,hxy,_⟩ := scale_bounds h
  exact (thermal_linear h.step).mp
    (stage_law (exact_resolvent hx) (exact_resolvent (hx.trans hxy)))

theorem first_space (c d : ℝ) :
    let x := meanStart a t δ (profile c d)
    let A := matrix a t δ
    let b := rhs t δ (profile c d)
    ∃ u ∈ space A (b-A x) 1, A (x+u)=b := by
  let x := meanStart a t δ (profile c d)
  let A := matrix a t δ
  let b := rhs t δ (profile c d)
  let v := scalar t δ*attenuation (gapScale a t δ) none
  refine ⟨v • (b-A x),?_,?_⟩
  · rw [space]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨v,rfl⟩)
  have he : x+v • (b-A x)=stage a t δ c d none := by
    unfold b A x v
    rw [starting_residual,weighted_center,stage]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,profile,attenuation]
    have hv := scalar_positive h.step t
    have hw : 0 < 1+gapScale a t δ := by
      obtain ⟨hx,hy,_⟩ := scale_bounds h
      linarith only [hx,hy]
    rw [←show scalar t δ=1+meanScale t δ from rfl]
    field_simp
    ring
  exact (congrArg A he).trans (exact_mode h c d)

theorem single_cg (c d : ℝ) :
    cgTemp a t δ (profile c d) 1=stage a t δ c d none := by
  let x := meanStart a t δ (profile c d)
  let A := matrix a t δ
  let b := rhs t δ (profile c d)
  have hg := ((FullKrylov.reach_iff A b x 1).mp (first_space h c d)).1
  have hs := FullKrylov.closed A (b-A x)
  have hA := WeightedGraph.setup (weight_pos a) Buried.exchange_law
    (coupling_nonneg h.time h.step)
  have hv := ExactCG.exact _ A b x _ hA.bs hA.bp hA.sa hA.ap hs.2 hs.1 1 hg
  exact matrix_injective h.time h.step a (hv.trans (exact_mode h c d).symm)

theorem single_gmres (c d : ℝ) (f : Temp → ℝ) (hf : f 0=0)
    (hp : ∀ Y, Y ≠ 0 → 0 < f Y) :
    let b := rhs t δ (profile c d)
    let A := matrix a t δ
    let x := meanStart a t δ (profile c d)
    (∃ u, Minimizes A b x 1 f u) ∧
      (∀ u, Minimizes A b x 1 f u → x+u=stage a t δ c d none) := by
  obtain ⟨he,hw⟩ := FullKrylov.attained _ _ _ _ f hf hp (first_space h c d)
  exact ⟨he,fun u hu => matrix_injective h.time h.step a
    ((hw u hu).trans (exact_mode h c d).symm)⟩

theorem profile_cg (hp : admissibleProfile c d) :
    Back D B z L hL t δ (row a D B z t (profile c d)) q ↔
      q=row a D B z (t+δ) (cgTemp a t δ (profile c d) 1) := by
  rw [single_cg h,implicit_iff D B z L hL h hp]

omit h in
theorem single_needed (hδ : 0 ≤ δ) (hd : d ≠ 0) :
    matrix a t δ (cgTemp a t δ (profile c d) 0) ≠ rhs t δ (profile c d) := by
  intro he
  have hh := starting_residual a t δ c d
  change matrix a t δ (meanStart a t δ (profile c d))=_ at he
  rw [he,sub_self] at hh
  have h₁ := congrFun hh 0
  have h₂ : mode 0 ≠ 0 := by norm_num [mode,s]
  exact (div_ne_zero (mul_ne_zero h₂ hd) (scalar_positive hδ t).ne') h₁.symm

end Kasumi.Fan
#print axioms Kasumi.Fan.weighted_center
#print axioms Kasumi.Fan.starting_residual
#print axioms Kasumi.Fan.exact_mode
#print axioms Kasumi.Fan.first_space
#print axioms Kasumi.Fan.single_cg
#print axioms Kasumi.Fan.single_gmres
#print axioms Kasumi.Fan.profile_cg
#print axioms Kasumi.Fan.single_needed
