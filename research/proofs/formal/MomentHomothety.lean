import MomentRadial

/-! A finite two-radius mean value identity holds for an arbitrary C^N response, including at zero width. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {s : ℝ}

theorem homothety (h : Smooth a (N+1) D) (hn : 2≤N) (hb : b.lo<b.hi)
    (hl : a.lo≤b.lo) (hh : b.hi≤a.hi) (hl' : a.lo≤c.lo) (hh' : c.hi≤a.hi)
    (hx : x=b.lo ∨ x=b.hi) (hs : 0≤s) (hs' : s≤1)
    (he : c.lo=affine x s b.lo) (hf : c.hi=affine x s b.hi) :
    ∃ z, Admits a z ∧ extremum b N D-extremum c N D=
      (amplitude b N-amplitude c N)*D N z := by
  let E := extend a D (N+1)
  let f := fun t => extremum b N (zoom E x t)
  let g := fun t : ℝ => t^N*amplitude b N
  let dg := fun t : ℝ => N*t^(N-1)*amplitude b N
  have hf' (t : ℝ) : HasDerivAt f (velocity b N E x t) t := radius_der h (by omega) b N x t
  have hg' (t : ℝ) : HasDerivAt g (dg t) t := (hasDerivAt_pow N t).mul_const _
  have hi (p : ℝ) : p=affine x 1 p := by unfold affine;ring
  have h₁ : f 1=extremum b N D := radius_eq h hl hh (hi _) (hi _)
  have h₂ : f s=extremum c N D := radius_eq h hl' hh' he hf
  have h₃ : g 1=amplitude b N := by simp [g]
  have h₄ : g s=amplitude c N := (scale_amplitude he hf _).symm
  rw [←h₁,←h₂,←h₃,←h₄]
  rcases hs'.eq_or_lt with rfl|ht
  · exact ⟨a.lo,⟨le_rfl,a.valid⟩,by ring⟩
  obtain ⟨t,hθ,hv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f _ ht
    (fun y _ => (hf' y).continuousAt.continuousWithinAt) (fun y _ => hf' y)
    g dg (fun y _ => (hg' y).continuousAt.continuousWithinAt) (fun y _ => hg' y)
  have ht' := hs.trans_lt hθ.1
  obtain ⟨z,hz,hfz⟩ := ratio_at h hn hb hx ht'
  have ht0 := cosine_mass hb hn
  have hpos : 0<dg t := by unfold dg; positivity
  change velocity b N E x t = dg t*D N z at hfz
  rw [hfz] at hv
  refine ⟨z,hz,mul_left_cancel₀ hpos.ne' ?_⟩
  linarith only [hv]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.homothety
