import ImpactCurvedIntegral

/-! With fixed gas parameters, the net thermal observation alone suffices
to separate the reversible work and the shock heat. All tests together
determine the front speed and its weighted transverse sound image, even
when the gas parameters of two experiments differ. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (H : Sheet) (f g : Profile) (p : Params) (D : ℝ)

def coeff := Crossing.reversibleFactor p + Crossing.heatFactor p
def thermalImage (y : Vec) := coeff p * sound H f g y

theorem work_positive : 0 < Crossing.reversibleFactor p := by
  have hm := (down p).density
  have h := Real.exp_lt_exp.mpr
    (lt_mul_of_one_lt_left (Real.log_pos (Crossing.compression p)) p.exponent)
  rw [Real.exp_log hm] at h
  apply div_pos _ (sub_pos.mpr p.exponent)
  apply mul_pos (zero_lt_one.trans p.incident)
  exact sub_pos.mpr ((lt_div_iff₀ hm).mpr (mul_lt_mul_of_pos_left h (up p).pressure))

theorem coeff_pos : 0 < coeff p := add_pos (work_positive p) (Crossing.factor_pos p)

theorem raw {φ : Scalar} (hp : Test φ) :
    Flow.observed (mesh H f g p D) φ = coeff p * area (shock D) (sound H f g) φ := by
  have h := reading_integral H f g p D hp
  rw [reading,work_integral H f g p D hp] at h
  rw [coeff,add_mul]
  linarith only [h]

theorem split_raw {φ : Scalar} (hp : Test φ) :
    Flow.work (mesh H f g p D) (loads p D) φ =
      Crossing.reversibleFactor p / coeff p * Flow.observed (mesh H f g p D) φ ∧
    Flow.heats (mesh H f g p D) (loads p D) φ =
      ![Crossing.heatFactor p / coeff p * Flow.observed (mesh H f g p D) φ,0,0,0,0] := by
  rw [raw H f g p D hp,work_integral H f g p D hp,heating H f g p D hp,
    ←mul_assoc,←mul_assoc,div_mul_cancel₀ _ (coeff_pos p).ne',div_mul_cancel₀ _ (coeff_pos p).ne']
  exact ⟨rfl,rfl⟩

theorem raw_area {φ : Scalar} (hp : Test φ) :
    Flow.observed (mesh H f g p D) φ = area (shock D) (thermalImage H f g p) φ := by
  rw [raw H f g p D hp]
  simp only [area,thermalImage,mul_assoc,integral_const_mul]

theorem raw_pos {φ : Scalar} (hp : Test φ) (hn : 0 ≤ φ)
    (y : Vec) (hy : 0 < φ (face (shock D) y)) :
    0 < Flow.observed (mesh H f g p D) φ := by
  have h := reading_pos H f g p D hp hn y hy
  rw [reading_integral H f g p D hp] at h
  rw [raw H f g p D hp]
  exact mul_pos (coeff_pos p) (pos_of_mul_pos_right h (Crossing.factor_pos p).le)

theorem probe {A : Set X} (ha : IsOpen A) {x : X} (hx : x ∈ A) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ φ x = 1 ∧ tsupport φ ⊆ A := by
  obtain ⟨ψ,hψ,hc,he⟩ := local_plateau ha (isCompact_singleton (x := x))
    (singleton_subset_iff.mpr hx)
  refine ⟨ψ * ψ,⟨hψ.smooth.mul hψ.smooth,hψ.cpt.mul_right⟩,fun _ => mul_self_nonneg _,
    ?_,tsupport_mul_subset_left.trans hc⟩
  simp [he x (mem_singleton x)]

theorem detectable (t z : ℝ) {A : Set X} (ha : IsOpen A) (hx : crossing H D t z ∈ A) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ tsupport φ ⊆ A ∧ 0 < reading H f g p D φ := by
  obtain ⟨φ,hφ,hn,he,hc⟩ := probe ha hx
  refine ⟨φ,hφ,hn,hc,reading_pos H f g p D hφ hn ![t,H.h z,z] ?_⟩
  rw [shock_face]
  change 0 < φ (crossing H D t z)
  rw [he]
  exact one_pos

def SameData (a b : Flow.Mesh Unit) :=
  ∀ φ, Test φ → Flow.observed a φ = Flow.observed b φ

variable {H f g p D} {K : Sheet} {u v : Profile} {q : Params} {E : ℝ}

theorem speed_unique (h : SameData (mesh H f g p D) (mesh K u v q E)) : D = E := by
  by_contra hne
  let y : Vec := ![1,0,0]
  let A := {x | level (shock E) x ≠ 0}
  have ha : IsOpen A := isOpen_ne_fun (level_smooth (shock E)).continuous continuous_const
  have hx : face (shock D) y ∈ A := by
    simp [A,shock_level,shock_face,y,sub_ne_zero.mpr hne]
  obtain ⟨φ,hφ,hn,he,hc⟩ := probe ha hx
  have hp := raw_pos H f g p D hφ hn y (he.symm ▸ one_pos)
  have hz (a : Vec) : φ (face (shock E) a) = 0 :=
    if_outside ((subset_tsupport _).trans hc) (fun hs => hs (level_face _ _))
  rw [h φ hφ,raw_area K u v q E hφ] at hp
  simp [area,hz] at hp

theorem image_nice : Nice (thermalImage H f g p) :=
  (nice continuous_const).mul (sound_nice H f g)

theorem data_iff :
    SameData (mesh H f g p D) (mesh K u v q E) ↔
      D = E ∧ thermalImage H f g p =ᵐ[volume] thermalImage K u v q := by
  constructor
  · intro h
    have hd := speed_unique h
    subst E
    refine ⟨rfl,?_⟩
    have he := area_unique (shock D) isOpen_univ
      (image_nice (H := H) (f := f) (g := g) (p := p))
      (image_nice (H := K) (f := u) (g := v) (p := q))
      (fun φ hp _ => by rw [←raw_area _ _ _ _ _ hp,←raw_area _ _ _ _ _ hp,h φ hp])
    exact he.mono fun _ hy => hy (mem_univ _)
  rintro ⟨rfl,he⟩ φ hp
  rw [raw_area _ _ _ _ _ hp,raw_area _ _ _ _ _ hp]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  simp only [hy]

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.work_positive
#print axioms Kasumi.Impact.Atlas.Curved.coeff_pos
#print axioms Kasumi.Impact.Atlas.Curved.raw
#print axioms Kasumi.Impact.Atlas.Curved.split_raw
#print axioms Kasumi.Impact.Atlas.Curved.raw_area
#print axioms Kasumi.Impact.Atlas.Curved.raw_pos
#print axioms Kasumi.Impact.Atlas.Curved.probe
#print axioms Kasumi.Impact.Atlas.Curved.detectable
#print axioms Kasumi.Impact.Atlas.Curved.speed_unique
#print axioms Kasumi.Impact.Atlas.Curved.image_nice
#print axioms Kasumi.Impact.Atlas.Curved.data_iff
