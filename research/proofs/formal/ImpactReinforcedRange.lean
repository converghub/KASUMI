import ImpactReinforcedAdaptive

/-! At any realized solid point the admissible transverse curvature
in the twin family is exactly a closed half-line, even after a finite
adaptive survey. Its lower endpoint is the chosen sufficient design,
not an optimal lower bound for all smooth elastic energies. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)
open Crossing (Profile)

variable {α : Type} (r : Rig) (f : Profile) (c : Rim.Arc)

def Consistent (plan : Bank r → Survey α) (ε : ℝ) (S : Material) :=
  (∃ w, Twin r w S) ∧ Close S (baseline r) ε ∧ bank r S = bank r (baseline r) ∧
    test r plan S = test r plan (baseline r)

def minimumResponse := 2 * weight r * r.d.k

theorem spectrum (plan : Bank r → Survey α) {ε : ℝ} (hε : 0 < ε)
    {x : X} (hx : x ∈ Rim.domain r c) (hy : 1 < x 2) (i : Bool) :
    {v | ∃ S, Consistent r plan ε S ∧ response r f c S x i = v} = Ici (minimumResponse r) := by
  ext v
  constructor
  · rintro ⟨S,⟨⟨w,h⟩,_⟩,rfl⟩
    rw [response_eq h f c hx hy]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.lower (by norm_num))
      r.d.stiffness.le
  intro hv
  rcases (show minimumResponse r ≤ v from hv).eq_or_lt with h₀|h₀
  · refine ⟨baseline r,⟨⟨_,base_twin r⟩,fun X => ?_,rfl,rfl⟩,?_⟩
    · simpa only [sub_self,abs_zero,norm_zero,add_zero] using hε
    rw [response_eq (base_twin r) f c hx hy]
    exact h₀
  let w := v / (2*r.d.k)
  have hw : weight r < w := by
    apply (lt_div_iff₀ (mul_pos zero_lt_two r.d.stiffness)).mpr
    unfold minimumResponse at h₀
    linarith only [h₀]
  obtain ⟨A,ha,hc,he,hp⟩ := blind r plan hw hε
  refine ⟨A,⟨⟨_,ha⟩,hc,he,hp⟩,?_⟩
  rw [response_eq ha f c hx hy]
  change 2 * (v / (2*r.d.k)) * r.d.k = v
  have hk := r.d.stiffness
  field_simp
  ring

def station := Rail.station r (window r) (3/2)

theorem station_inside : station r ∈ Rim.span r c (window r) :=
  Rim.contains (window_pos r) (by linarith only [c.radius]) (by norm_num)
    (by rw [abs_zero]; exact half_pos c.radius)

theorem station_domain : station r ∈ Rim.domain r c :=
  (rim_window (r := r) (c := c)).inside (station_inside r c)

theorem station_solid : 1 < station r 2 := by
  change (1:ℝ) < 3/2
  norm_num

theorem no_finite_upper (plan : Bank r → Survey ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w S, Twin r w S ∧ Realized r f c w S ∧ Close S (baseline r) ε ∧
      bank r S = bank r (baseline r) ∧ test r plan S = test r plan (baseline r) ∧
      ∀ i, test r plan S < response r f c S (station r) i := by
  obtain ⟨w,S,h,hc,he,hp,hr⟩ := blind_large r plan hε (test r plan (baseline r))
  refine ⟨w,S,h,realized h f c,hc,he,hp,?_⟩
  rw [hp]
  exact (hr r (family_self r) f c).2 _ (station_domain r c) (station_solid r)

theorem no_finite_error (plan : Bank r → Survey (ℝ × ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S, Consistent r plan ε S ∧
      ∀ i, (test r plan S).2 < |response r f c S (station r) i - (test r plan S).1| := by
  let pair := test r plan (baseline r)
  obtain ⟨w,S,h,hc,he,hp,hr⟩ := blind_large r plan hε (pair.1+pair.2)
  refine ⟨S,⟨⟨w,h⟩,hc,he,hp⟩,fun i => ?_⟩
  rw [hp]
  have hl := (hr r (family_self r) f c).2 _ (station_domain r c) (station_solid r) i
  exact (lt_sub_iff_add_lt'.mpr hl).trans_le (le_abs_self _)

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.spectrum
#print axioms Kasumi.Impact.Atlas.Reinforced.station_inside
#print axioms Kasumi.Impact.Atlas.Reinforced.station_domain
#print axioms Kasumi.Impact.Atlas.Reinforced.station_solid
#print axioms Kasumi.Impact.Atlas.Reinforced.no_finite_upper
#print axioms Kasumi.Impact.Atlas.Reinforced.no_finite_error
