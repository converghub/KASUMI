import PressureExactIdentity

/-! Rational input and rational maximum force every maximizing location to be rational unless the work is constant. No eigenvalue isolation, mesh rank condition, or endpoint inverse is needed. -/
noncomputable section
namespace Kasumi.PressureExact
open Finset PressureWork
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} {p : Vec V} {f : Vec E} (hc : RationalCase g k u p f)
  {x : ℝ} (hx : x ∈ Domain) {q : ℚ}

include hs hw hc

theorem irrational_stationary (hi : Irrational x) (hp : PeakAt (workAt g k u p f) x)
    (he : workAt g k u p f x=q) :
    let z := solution (interpolate g k hx) u 0
    diagonal (k.s-g.s) z = 0 ∧ sqN (k.s-g.s) p = 0 ∧
    ∀ t, ∀ ht : t ∈ Domain, Solves (interpolate g k ht) u z := by
  obtain ⟨y,hy,h⟩ := other_value hi
  have h₀ : 0 < x := lt_of_le_of_ne hx.1 hi.ne_zero.symm
  have h₁ : x < 1 := lt_of_le_of_ne hx.2 hi.ne_one
  let z := solution (interpolate g k hx) u 0
  have hz : Solves (interpolate g k hx) u z := solved ..
  have hm := critical_peak g k hx hs hw u p f hz h₀ h₁ hp he
  have hM : TracksMap x y (A g) :=
    tracks_mesh g (fixed_rat hc.conductance) (fixed_rat hc.initial)
  have hd : FixedVec x y (k.s-g.s) := fixed_sub (fixed_rat hc.terminal) (fixed_rat hc.initial)
  have hL := path_pencil g k hx hs hw
  have hr : Twins x y (B g u) (B g u) 0 := by
    simpa only [map_zero] using
      tracks_net g (fixed_twins (fixed_rat (x:=x) (y:=y) hc.predicted))
  have hk : Reach x y z :=
    cg_reach _ h (fun _ h' => reach_pencil hM (tracks_diag hd) hL h') _ (twins_reach hr) _
  obtain ⟨hz',hd',hall⟩ := flat_pencil h hM (tracks_diag hd) hL hr
    (constant_fixed g k hc h q) (fixed_square hd (fixed_rat hc.pressure)) hm
    hy (diag_symm _) (positive_mesh _) hk
  refine ⟨hz',hd',fun t ht => ?_⟩
  rw [Solves,path_pencil g k ht hs hw]
  exact hall t

include hx

theorem irrational_flat (hi : Irrational x) (hp : PeakAt (workAt g k u p f) x)
    (he : workAt g k u p f x=q) :
    ∀ t ∈ Domain, workAt g k u p f t=q := by
  obtain ⟨_,hd,hall⟩ := irrational_stationary g k hs hw hc hx hi hp he
  intro t ht
  have hh := (contact_iff g k hx hw u p f (hall x hx) q).mp he
  rw [contact_iff g k ht hw u p f (hall t ht) q,hd] at *
  simpa using hh

theorem rational_location (hp : PeakAt (workAt g k u p f) x)
    (he : workAt g k u p f x=q) :
    (∀ t ∈ Domain, workAt g k u p f t=q) ∨ ∃ r : ℚ, x=r := by
  by_cases hi : Irrational x
  · exact Or.inl (irrational_flat g k hs hw hc hx hi hp he)
  obtain ⟨r,hr⟩ := not_not.mp hi
  exact Or.inr ⟨r,hr.symm⟩

theorem rational_attainment (hp : PeakAt (workAt g k u p f) x)
    (he : workAt g k u p f x=q) :
    ∃ r : ℚ, (r:ℝ) ∈ Domain ∧ PeakAt (workAt g k u p f) r ∧ workAt g k u p f r=q := by
  rcases rational_location g k hs hw hc hx hp he with hall|⟨r,rfl⟩
  · have h₀ : ((0:ℚ):ℝ) ∈ Domain := by rw [Rat.cast_zero]; exact ⟨le_rfl,zero_le_one⟩
    exact ⟨0,h₀,fun t ht => le_of_eq ((hall t ht).trans (hall _ h₀).symm),hall _ h₀⟩
  exact ⟨r,hx,hp,he⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.irrational_stationary
#print axioms Kasumi.PressureExact.irrational_flat
#print axioms Kasumi.PressureExact.rational_location
#print axioms Kasumi.PressureExact.rational_attainment
