import bath_selection

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release
variable {d : Branch} {q : ℝ → ℝ} {u : Flow} {β s t z : ℝ}

/-- Enclose all intermediate times from endpoint data, including any step
which contains the gas impact. Neither net heat nor the solid contact is
assumed monotone. -/
theorem piston_window (hβ : β ∈ slab) (h : Piston d β q u)
    (hs : s ∈ slab) (ht : t ∈ slab) (hz : z ∈ Icc s t) :
    let k := relaxation d β q u
    shockInput d z ∈ Icc (shockInput d s) (shockInput d t) ∧
    dragH u z ∈ Icc (dragH u s) (dragH u t) ∧
    fluidH k u z ∈ Icc (fluidH k u s) (fluidH k u t) ∧
    solidH k u z ∈ Icc (solidH k u s) (solidH k u t) ∧
    slipH (mix d) u z ∈ Icc (slipH (mix d) u s) (slipH (mix d) u t) ∧
    q z ∈ Icc (q s) (q t) ∧ shift q z ∈ Icc (shift q s) (shift q t) ∧
    kinetic q z ∈ Icc (kinetic q s) (kinetic q t) ∧
    temp d u z ∈ Icc (temp d u s) (temp d u t) ∧
    remaining d q u z ∈ Icc (temp d u s - kinetic q t) (temp d u t - kinetic q s) ∧
    axis d (shift q z) z edge ∈ Icc (axis d (shift q t) t edge) (axis d (shift q s) s edge) ∧
    axis d (shift q z) z 0 ∈ Icc (contactU d * t + shift q s) (contactU d * s + shift q t) := by
  have hm : z ∈ slab := ⟨hs.1.trans hz.1,hz.2.trans ht.2⟩
  have hk (a : ℝ) (_ : a ∈ slab) : 0 ≤ relaxation d β q u a :=
    le_trans (by norm_num) (rate_window hβ _ _ _ _).1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := heat_grows h.rays.solves (mix_range d) hk hs.1 hz.1 hm
  obtain ⟨g₁,g₂,g₃,g₄⟩ := heat_grows h.rays.solves (mix_range d) hk hm.1 hz.2 ht
  obtain ⟨hq,_,hp,ha⟩ := piston_bounds hβ h
  have he := (temp_grows hβ h.rays).monotoneOn
  have pq := hp.monotoneOn hs hm hz.1
  have qp := hp.monotoneOn hm ht hz.2
  have ps := ha.monotoneOn hs hm hz.1
  have sp := ha.monotoneOn hm ht hz.2
  have hK : kinetic q z ∈ Icc (kinetic q s) (kinetic q t) :=
    ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ (hq _ hs).1 pq 2) (by norm_num),
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (hq _ hm).1 qp 2) (by norm_num)⟩
  have ha' (a : ℝ) (haa : a ∈ slab) := (advanced_motion d u (shift_size hβ h haa).1 haa).2
  have hw : Antitone (surfaceAt d) := fun _ _ hab =>
    add_le_add le_rfl (mul_le_mul_of_nonpos_left (max_le_max (sub_le_sub hab (le_refl (hit d))) le_rfl)
      (surface_goes_left d).le)
  refine ⟨⟨shockInput_mono d hz.1,shockInput_mono d hz.2⟩,⟨h₁,g₁⟩,⟨h₂,g₂⟩,⟨h₃,g₃⟩,⟨h₄,g₄⟩,
    ⟨pq,qp⟩,⟨ps,sp⟩,hK,⟨he hs hm hz.1,he hm ht hz.2⟩,?_,?_,?_⟩
  · rw [heat_split]
    exact ⟨sub_le_sub (he hs hm hz.1) hK.2,sub_le_sub (he hm ht hz.2) hK.1⟩
  · rw [(ha' _ hm).1,(ha' _ hs).1,(ha' _ ht).1]
    exact ⟨sub_le_sub (hw hz.2) sp,sub_le_sub (hw hz.1) ps⟩
  · rw [(ha' _ hm).2,contact_trace d hm]
    exact ⟨add_le_add (mul_le_mul_of_nonpos_left hz.2 (motion_left d).le) ps,
      add_le_add (mul_le_mul_of_nonpos_left hz.1 (motion_left d).le) sp⟩

theorem reading_radius {x l r : ℝ} (hx : x ∈ Icc l r) :
    |x - (l+r)/2| ≤ (r-l)/2 := by
  apply abs_le.mpr
  constructor <;> linarith only [hx.1,hx.2]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.piston_window
#print axioms Kasumi.Bath.reading_radius
