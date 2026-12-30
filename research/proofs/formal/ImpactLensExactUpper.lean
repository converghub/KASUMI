import ImpactLensExactDemand
import ImpactLensExactOpen

/-! A finite upper bound with no implicit-energy stopping constraint. All normalized admissible histories are covered, including early overshoot in dissipation. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

theorem transfer_bound (h : legal t) (hp : 0 < p) (s : ℝ) (N : ℕ) (T : ℝ) {y z : Channels}
    (hy : ∀ j, |y j-z j| ≤ ε) (i : Fin 8) :
    |recover t p T N s y i-recover t p T N s z i| ≤ price t p (penalty T N s)*ε := by
  have hε := (abs_nonneg _).trans (hy 1)
  let m := embed (geometry t)
  have hc (j) : |solution m p y j - solution m p z j| ≤ massCost m p j/p*ε := by
    rw [←flat]
    exact radius_bound m hp hy j
  have hu (j) : |solution m p y j - solution m p z j| ≤ factor t p*ε := by
    rw [←design_cost h,amplification,shape_modes]
    exact (hc j).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ((all_cost m hp _).mpr le_rfl j) hp.le) hε)
  have hd : |solution m p y 1 - solution m p z 1| ≤ charged t p*ε := by
    rw [charged,←nonshock _ (by decide : (1:Fin 5) ≠ 0) p]
    exact hc 1
  rw [price,max_mul_of_nonneg _ _ hε,mul_assoc (penalty T N s)]
  exact lift_weighted T N s _ _ hu hd i

theorem physical_bound (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) (hw : Relax.Admissible 1 w N)
    (y : Channels) (hy : ∀ i, |y i-readings h hp r f c v T a b i| ≤ ε) (i : Fin 8) :
    |recover t p T N (w N) y i-solveBook r f c v T a b N w i| ≤
      price t p (penalty T N (w N))*ε := by
  rw [←exact_eight h f v hp hD hb hT ht hn hw]
  exact transfer_bound h hp _ _ _ hy i

theorem survey_bound (hb : Band c a b) (hn : 0 < N) (hw : Relax.Admissible 1 w N) :
    globalRisk r f c v p T a b ε N w
      (fun y => surveyRun y (instrument h v hp hb T N (w N))) (price t p (penalty T N (w N))*ε) := by
  intro q g hq y hy
  dsimp only
  rw [instrument,static_run]
  have hh := hq.admissible
  exact physical_bound h g v hp hh.fixed hb hh.start (hh.duration.le.trans (min_le_left _ _))
    hn hw (y ∘ position h v hp hb) (fun i => hy (position h v hp hb i))

theorem approach (hb : Band c a b) (hn : 0 < N) (hw : Relax.Admissible 1 w N)
    {K : ℝ} (hK : demand p (penalty T N (w N)) < K) :
    ∀ᶠ n in atTop, ∃ j : legal (trial n), ∀ ε,
      globalRisk r f c v p T a b ε N w
        (fun y => surveyRun y (instrument j v hp hb T N (w N))) (K*ε) := by
  filter_upwards [eventually_legal,(price_limit hp _).eventually_lt_const hK] with n j hj
  refine ⟨j,fun ε q g hq y hy i => ?_⟩
  have hε := (abs_nonneg _).trans (hy (position j v hp hb 1))
  exact (survey_bound j f v hp hb hn hw q g hq y hy i).trans (mul_le_mul_of_nonneg_right hj.le hε)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.transfer_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.physical_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.survey_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.approach
