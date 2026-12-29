import ImpactReinforcedTraction

/-! When a positive calibration radius is supplied, the last point
already attains the minimax error for a uniform deterministic traction
tolerance over the whole interval. Such a radius cannot be inferred
uniformly for the smooth family. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig tilt)
open Crossing (Profile)

def ValidThrough (S : Material) (F : Mat) (v T : ℝ) :=
  ∀ t ∈ Icc 0 T, probe S F t = v * gain t

def Compatible (S : Material) (F : Mat) (T ε : ℝ) (y : ℝ → ℝ) :=
  ∀ t ∈ Icc 0 T, |y t - probe S F t| ≤ ε

theorem gain_mono {t T : ℝ} (h : t ∈ Icc 0 T) : 0 ≤ gain t ∧ gain t ≤ gain T :=
  ⟨add_nonneg h.1 (pow_nonneg h.1 _),add_le_add h.2 (pow_le_pow_left₀ h.1 h.2 _)⟩

theorem valid_near {r : Rig} {w : ℝ} {S : Material} {x : X} (h : Twin r w S)
    (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2) (j : Bool) :
    ∃ T > 0, ValidThrough S (tilt (Rail.stretchJ r j) (Rail.angle r.d x)) (2*w*r.d.k) T := by
  obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp (probe_germ h hx hy j)
  refine ⟨η/2,half_pos hη,fun t ht => he ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  exact ht.2.trans_lt (half_lt_self hη)

theorem known_radius {S : Material} {F : Mat} {v T ε : ℝ} {y : ℝ → ℝ} (hT : 0 < T)
    (h : ValidThrough S F v T) (hy : Compatible S F T ε y) :
    |y T / gain T - v| ≤ ε / gain T := by
  have hg := gain_pos hT
  have ht := hy T ⟨hT.le,le_rfl⟩
  rw [h T ⟨hT.le,le_rfl⟩] at ht
  rw [div_sub' hg.ne',mul_comm (gain T) v,abs_div,abs_of_pos hg]
  exact div_le_div_of_nonneg_right ht hg.le

variable (r : Rig)

theorem no_common_radius (J G : ℝ) {T ε w : ℝ} (hT : 0 < T) (hε : 0 < ε) (hw : weight r < w) :
    ∃ S, Twin r w S ∧ Close S (baseline r) ε ∧
      ¬ ValidThrough S (tilt J G) (2*w*r.d.k) T := by
  let X := testShear (tilt J G) T
  obtain ⟨S,hS,hc⟩ := calibrate r hw hε (finite_singleton X)
  refine ⟨S,hS,hc.close,fun hv => ?_⟩
  have hp : probe S (tilt J G) T = probe (baseline r) (tilt J G) T :=
    congrArg (fun p : ℝ × Mat => p.2 1 0) (hc.measured X (mem_singleton _))
  rw [hv T ⟨hT.le,le_rfl⟩,baseline,probe_law] at hp
  have ne := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hw zero_lt_two) r.d.stiffness) (gain_pos hT)
  exact ne.ne hp.symm

def Accuracy (F : Mat) (T ε : ℝ) (decode : Bank r → (ℝ → ℝ) → ℝ) (R : ℝ) :=
  ∀ w S, Twin r w S → ValidThrough S F (2*w*r.d.k) T → ∀ y, Compatible S F T ε y →
    |decode (bank r S) y - 2*w*r.d.k| ≤ R

theorem homogeneous (w : ℝ) (hw : weight r ≤ w) : Twin r w (material r w) := by
  refine ⟨material_physical r hw,hw,?_,fun _ _ _ => EventuallyEq.rfl⟩
  intro F hF
  have h := discrepancy_physical r.d.stiffness
  have he : Rail.reinforced r.d.k F = Rail.store r.d.k F := sub_eq_zero.mp hF
  have hp : Rail.reinforcedPiola r.d.k F = Rail.piola r.d.k F :=
    sub_eq_zero.mp (piola_vanishes h.smooth h.nonneg hF)
  have hm (z : ℝ) : Rail.Armour.piola z r.d.k F = Rail.piola r.d.k F := by
    funext i j
    simp only [Rail.Armour.piola,hp,sub_self,mul_zero,add_zero]
  simp only [firstJet,baseline,material,Rail.Armour.energy_affine,he,hm,sub_self,mul_zero,add_zero]

def decodeLast (T : ℝ) (_ : Bank r) (y : ℝ → ℝ) := y T / gain T

theorem optimal_upper {T : ℝ} (hT : 0 < T) (ε : ℝ) (F : Mat) :
    Accuracy r F T ε (decodeLast r T) (ε / gain T) :=
  fun _ _ _ h _ hy => known_radius hT h hy

theorem optimal_lower (J G : ℝ) {T ε R : ℝ} (hT : 0 < T) (he : 0 ≤ ε)
    {decode : Bank r → (ℝ → ℝ) → ℝ}
    (hd : Accuracy r (tilt J G) T ε decode R) : ε / gain T ≤ R := by
  let l := weight r
  let a := ε / gain T
  let h := l + a / r.d.k
  let v := 2*l*r.d.k
  let y := fun t => (v+a) * gain t
  have hg := gain_pos hT
  have ha : 0 ≤ a := div_nonneg he hg.le
  have hh : weight r ≤ h := le_add_of_nonneg_right (div_nonneg ha r.d.stiffness.le)
  have heq : 2*h*r.d.k = v + 2*a := by
    unfold h v
    have hk := r.d.stiffness
    field_simp
    ring
  have hr (t : ℝ) (ht : t ∈ Icc 0 T) : |a * gain t| ≤ ε := by
    obtain ⟨hp,hu⟩ := gain_mono ht
    rw [abs_of_nonneg (mul_nonneg ha hp)]
    exact (mul_le_mul_of_nonneg_left hu ha).trans_eq (div_mul_cancel₀ _ hg.ne')
  have h₁ : Compatible (material r l) (tilt J G) T ε y := by
    intro t ht
    rw [probe_law]
    convert hr t ht using 2
    unfold y v
    ring
  have h₂ : Compatible (material r h) (tilt J G) T ε y := by
    intro t ht
    rw [probe_law,heq,←abs_neg]
    convert hr t ht using 2
    unfold y
    ring
  have hv (w : ℝ) : ValidThrough (material r w) (tilt J G) (2*w*r.d.k) T :=
    fun t _ => probe_law _ _ _ _ _
  have hl := homogeneous r l le_rfl
  have hu := homogeneous r h hh
  have lo := hd _ _ hl (hv l) y h₁
  have hi := hd _ _ hu (hv h) y h₂
  rw [bank_eq hl] at lo
  rw [bank_eq hu,heq] at hi
  change |decode (bank r (baseline r)) y - v| ≤ R at lo
  change a ≤ R
  linarith only [(abs_le.mp lo).2,(abs_le.mp hi).1]

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.gain_mono
#print axioms Kasumi.Impact.Atlas.Reinforced.valid_near
#print axioms Kasumi.Impact.Atlas.Reinforced.known_radius
#print axioms Kasumi.Impact.Atlas.Reinforced.no_common_radius
#print axioms Kasumi.Impact.Atlas.Reinforced.homogeneous
#print axioms Kasumi.Impact.Atlas.Reinforced.optimal_upper
#print axioms Kasumi.Impact.Atlas.Reinforced.optimal_lower
