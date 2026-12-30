import ImpactLensExactDemand

/-! Sharp all-view risk for a known arbitrary admissible solver path. The lower bound perturbs only actual physical alternatives and includes arbitrary subbands and frames. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

theorem ideal_drag (hp : 0 < p) (x y : Channels)
    (hy : ∀ j, |y j - idealSignal p x j| ≤ ε) :
    |idealDecode p y 1 - x 1| ≤ dragFloor p*ε := by
  have he (u : Channels) : idealDecode p u 1 = solution limitMatrix p u 1 := by
    have hc (j : Fin 5) : idealRows p 1 j = decodeRows limitMatrix p 1 j := (drag_limit j).symm
    simp only [idealDecode,solution,hc]
  have hm : massCost limitMatrix p 1 / p = dragFloor p := by
    rw [nonshock _ (by decide : (1:Fin 5) ≠ 0),limiting_cost 1 (by decide)]
    simp [rowCost,dragFloor,div_div,mul_comm]
  have hr := radius_bound limitMatrix hp (d:=fun _ => ε) hy 1
  rwa [←he,←he,ideal_inverse hp,flat,hm] at hr

theorem countable_upper (hp : 0 < p) (hb : Band c a b) (hε : 0 ≤ ε)
    (hn : 0 < N) (hw : Relax.Admissible 1 w N) :
    globalRisk r f c v p T a b ε N w (limitBook v hp hb T N (w N))
      (demand p (penalty T N (w N))*ε) := by
  intro q g hq y hy
  have hh := hq.admissible
  have he := limit_error g v hp hb hh hy
  rw [(solver_book g v hh.fixed hb hh.start (hh.duration.le.trans (min_le_left _ _)) hn hw).2,
    demand,max_mul_of_nonneg _ _ hε,mul_assoc (penalty T N (w N))]
  exact lift_weighted T N (w N) _ _ (ideal_error hp _ _ hε he) (ideal_drag hp _ _ he)

theorem countable_lower (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ N w, 0 < N → Relax.Admissible 1 w N →
      ∀ F R, globalRisk r f c v p T a b ε N w F R → demand p (penalty T N (w N))*ε ≤ R := by
  obtain ⟨u,hu,hm⟩ := global_lower f v hp hr hb
  obtain ⟨z,hz,hd⟩ := line_window f v (hardDirection p) hr hb
  refine ⟨min u z,lt_min hu hz,fun ε hε n w hn hw F R hF => ?_⟩
  rw [demand,max_mul_of_nonneg _ _ hε.1,max_le_iff]
  refine ⟨hm ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ n w F R hF,?_⟩
  obtain ⟨i,k,hk,hi⟩ := winner T n (w n)
  let y := cappedScan r f c p T a b
  let x := (report r f c v T a b).drag
  have h (t : ℝ) (ht : |t| = ε) : |F y i-k*(x+t*dragFloor p)| ≤ R := by
    obtain ⟨q,g,hq,hg⟩ := hd t (ht.le.trans (hε.2.trans (min_le_right _ _)))
    have hc := hq.admissible
    have hh := hF q g hq y (fun d =>
      (capped_shift f v hr hb hc hg d (strict_unit hp d).le).trans ht.le) i
    rw [(solver_book g v hc.fixed hb hc.start (hc.duration.le.trans (min_le_left _ _)) hn hw).2,
      hi,hg] at hh
    simpa [x,physicalChannels,hardDirection,dragMode] using hh
  rw [←hk]
  exact opposite x (F y i) k hε.1 (drag_floor_pos hp).le
    (h ε (abs_of_nonneg hε.1)) (h (-ε) (by rw [abs_neg,abs_of_nonneg hε.1]))

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.ideal_drag
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.countable_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.countable_lower
