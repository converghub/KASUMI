import medium_ann_inverse_heat

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus

/-! Identifiability for a known geometry, inertia and elastic response.
Uniqueness allows a competing pressure and does not assume that the
competing parameters or the competing slip are positive. -/

structure Identified (b t P L A ρl ρs α μ G η β s : ℝ) : Prop where
  positive : 0 < tapDet (rate b t) (face b t) (radius b t (L/2)) (radius b t L)
  recover : recoverTaps b t L A ρl ρs G (observe b t P L A ρl ρs α μ G η β s) =
    ⟨α,μ,η,β⟩
  unique : ∀ P' α' μ' η' β' s' : ℝ,
    observe b t P' L A ρl ρs α' μ' G η' β' s' = observe b t P L A ρl ρs α μ G η β s →
      α' = α ∧ μ' = μ ∧ η' = η ∧ β' = β ∧ s' = s
  stable : ∀ (ε : ℝ) (p : Taps),
    TapNoise ε p (observe b t P L A ρl ρs α μ G η β s) → ε < p.slip →
      let H := rate b t
      let q := face b t
      let m := radius b t (L/2)
      let u := radius b t L
      let v := radius b t (L+A)
      let f := recoverTaps b t L A ρl ρs G p
      TapBounds H q m u v ε p (observe b t P L A ρl ρs α μ G η β s) f ⟨α,μ,η,β⟩ ∧
      HeatBounds H q m u v ε p f α μ η β s

theorem identified {b t L A s : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hL : 0 < L) (hA : 0 < A) (hs : 0 < s) (P ρl ρs α μ G η β : ℝ) :
    Identified b t P L A ρl ρs α μ G η β s := by
  obtain ⟨hH,hq,hm,hu,hv⟩ := ordered_taps hb ht hL hA
  have h := recover_exact hb ht hL hA hs P ρl ρs α μ G η β
  refine ⟨tap_det_pos hH hq hm hu, h, ?_, ?_⟩
  · intro P' α' μ' η' β' s' hp
    have hsl : s' = s := congrArg Taps.slip hp
    subst s'
    have he := recover_exact hb ht hL hA hs P' ρl ρs α' μ' G η' β'
    rw [hp,h] at he
    exact ⟨congrArg Dissipation.darcy he.symm, congrArg Dissipation.liquid he.symm,
      congrArg Dissipation.solid he.symm, congrArg Dissipation.sleeve he.symm, rfl⟩
  · intro ε p hn he
    have hcoef := tap_bounds hb ht hL hA ρl ρs G hn he
    have hw := recovered_work_error hb ht hL hA ρl ρs G hn.outer hn.inner
    dsimp only at hw
    rw [h] at hcoef hw
    exact ⟨hcoef, heat_bounds hH hq hm hu hv hcoef rfl rfl hw⟩

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.identified
