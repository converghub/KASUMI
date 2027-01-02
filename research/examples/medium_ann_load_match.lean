import medium_ann_load_model

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set Driven
open scoped Topology

variable {d : LoadModel} {b t : ℝ} {p : Jet → ℝ}

theorem load_primitive (b t ρ α μ r : ℝ) :
    primitive b t ρ α μ r =
      ρ/2*Real.log (r^2)*slope b t + loadBand ρ α μ (rate b t) (r^2) := by
  unfold primitive loadBand
  rw [Real.log_pow]
  norm_num
  ring

theorem load_potential (d : LoadModel) (t : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    potential d.b t d.G (radius d.b t y) = loadSpring d ((face d.b t)^2) y := by
  have hr := radius_sq d.b t hy
  have hm : (radius d.b t y)^2-offset d.b t = d.b^2+2*y := by rw [hr,offset]; ring
  have he : Real.log ((face d.b t)^2+2*y) = 2*Real.log (radius d.b t y) := by
    rw [← hr,Real.log_pow]
    norm_num
  unfold potential loadSpring
  rw [hm,he,hr,offset]

def matchedForce (d : LoadModel) (P t : ℝ) :=
  P*t^4 + solidT d.b t P d.L d.ρl d.ρs d.α d.μ d.G d.η
    (radius d.b t (d.L+d.A))

theorem load_force (hL : 0 < d.L) (hA : 0 < d.A) (P t : ℝ) :
    matchedForce d P t = loadMass d ((face d.b t)^2)*slope d.b t +
      resistance d ((face d.b t)^2) (rate d.b t) := by
  dsimp only [matchedForce,solidT,liquidT]
  simp only [load_primitive, load_potential d t (add_pos hL hA).le,
    load_potential d t hL.le, radius_sq d.b t (add_pos hL hA).le, radius_sq d.b t hL.le]
  dsimp only [loadMass,resistance]
  ring

theorem load_trace (hb : 0 < d.b) (hL : 0 < d.L) (hA : 0 < d.A)
    (hl : 0 < d.ρl) (hs : 0 < d.ρs) (ht : 0 < t) {P : ℝ}
    (hp : p (loadState d.b t) = matchedForce d P t) :
    HasDerivAt (loadState d.b) (loadFlow d p (loadState d.b t)) t := by
  have hF := (load_mass_pos hL hA hl hs (sq_pos_of_pos (face_pos hb ht))).ne'
  have he : loadAccel d p (loadState d.b t) = slope d.b t := by
    unfold loadAccel
    rw [hp, load_force hL hA]
    dsimp only [loadState]
    rw [add_sub_cancel_right,mul_div_cancel_left₀ _ hF]
  have hq : HasDerivAt (fun u => (face d.b u)^2) (2*rate d.b t) t := by
    refine ((((hasDerivAt_id' t).pow 2).const_mul d.b).pow 2).congr_deriv ?_
    norm_num [rate]
    ring
  have hH : HasDerivAt (rate d.b) (slope d.b t) t := by
    exact (((hasDerivAt_id' t).pow 3).const_mul (2*d.b^2)).congr_deriv
      (by norm_num [slope]; ring)
  rw [loadFlow,he]
  exact (hasDerivAt_id' t).prodMk (hq.prodMk hH)

theorem load_matched (hb : 0 < d.b) (hL : 0 < d.L) (hA : 0 < d.A)
    (hl : 0 < d.ρl) (hs : 0 < d.ρs) (ht : 0 < t) {P T : ℝ}
    (hp : ∀ u ∈ Icc 0 T, p (loadState d.b (t+u)) = matchedForce d P (t+u)) :
    Path (loadFlow d p) loadDomain (loadState d.b t) T (fun u => loadState d.b (t+u)) := by
  refine ⟨by simp only [add_zero],?_⟩
  intro u hu
  have ht' := add_pos_of_pos_of_nonneg ht hu.1
  refine ⟨sq_pos_of_pos (face_pos hb ht'),?_⟩
  simpa only [one_smul] using
    (load_trace hb hL hA hl hs ht' (hp u hu)).scomp u ((hasDerivAt_id' u).const_add t)

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.load_primitive
#print axioms Kasumi.FreeBoundary.Medium.Annulus.load_potential
#print axioms Kasumi.FreeBoundary.Medium.Annulus.load_force
#print axioms Kasumi.FreeBoundary.Medium.Annulus.load_trace
#print axioms Kasumi.FreeBoundary.Medium.Annulus.load_matched
