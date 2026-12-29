import ImpactCrystal
import ImpactCrystalResponse
import ImpactCrystalModes

/-! Stable non-identifiability with all vector-valued plane-wave
polarizations and the full current differentials. At fixed compression
the sharp shear threshold for the first-family ordering is μ < K + B d².
The threshold is uniform in compression precisely when μ ≤ K. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

def waveAdmissible (A : Crystal) (ν v : Vec) (d q : ℝ) : Prop :=
  ∃ u a b, Realization A ν v d q u a b ∧ Strong A ν u d ∧ SegmentConvex A u d ∧
    FirstLax A ν v u d a b ∧ readings A ν v d u a b = experiment A ν v d 0

abbrev Decoder := Body → Body → Vec → ℝ → Response × Response → ℝ

def estimate (A : Crystal) (ν v : Vec) (d : ℝ) (decode : Decoder) (z : ℝ) :=
  decode (crystal A ν v 0) (crystal A ν v d) ν (speed A ν v d) (experiment A ν v d z)

variable (A : Crystal) {ν : Vec} (v : Vec) {d : ℝ}

theorem all_strengths (hn : dot ν ν = 1) (z : ℝ) :
    (∀ d, 0 < d → d < 1 →
      FirstLax A ν v (modified A d z) d (specificEntropy A 0) (specificEntropy A d - z)) ↔
      A.μ ≤ A.K := by
  constructor
  · intro h
    by_contra! hk
    have hb := A.stiffening
    let r := (A.μ-A.K) / (2*A.B)
    have hr : 0 < r := div_pos (sub_pos.mpr hk) (by positivity)
    let d := min (1/2) r
    have hd : 0 < d := lt_min (by norm_num) hr
    have hu : d < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hs := (first_lax_iff A v hn hd hu z).mp (h d hd hu)
    have ht : d * (2*A.B) ≤ A.μ - A.K := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [hs,ht,hk,mul_pos (mul_pos hb hd) (sub_pos.mpr hu)]
  exact fun hk _ hd hu => (first_lax_iff A v hn hd hu z).mpr (soft_shear A hk hd)

theorem wave_interval (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1) (q : ℝ) :
    (∃ z, |z| ≤ window A d ∧
      Realization A ν v d q (modified A d z) (specificEntropy A 0) (specificEntropy A d - z) ∧
      FirstLax A ν v (modified A d z) d (specificEntropy A 0) (specificEntropy A d - z) ∧
      Strong A ν (modified A d z) d ∧ SegmentConvex A (modified A d z) d ∧
      experiment A ν v d z = experiment A ν v d 0) ↔
    A.μ < A.K + A.B*d^2 ∧ lower A d ≤ q ∧ q ≤ upper A d := by
  rw [←interval_realization A v hn hd hu]
  constructor
  · rintro ⟨z,hz,r,h,_⟩
    exact ⟨(first_lax_iff A v hn hd hu z).mp h,z,hz,r⟩
  rintro ⟨hs,z,hz,r⟩
  exact ⟨z,hz,r,(first_lax_iff A v hn hd hu z).mpr hs,strong A ν hd hu hz,
    fun _ _ _ _ => segment_convex A hd hz,experiment_invariance A v hn hd z 0⟩

theorem wave_realization (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (hs : A.μ < A.K + A.B*d^2) {q : ℝ} (hq : lower A d ≤ q ∧ q ≤ upper A d) :
    waveAdmissible A ν v d q := by
  obtain ⟨z,_,r,h,he,hc,hr⟩ := (wave_interval A v hn hd hu q).mpr ⟨hs,hq⟩
  exact ⟨_,_,_,r,he,hc,h,hr⟩

theorem response_minimax (hn : dot ν ν = 1) (hd : 0 < d) (decode : Decoder) (r : ℝ) :
    (∀ z, |z| ≤ window A d → |irreversible A d z - estimate A ν v d decode z| ≤ r) ↔
    |estimate A ν v d decode 0 - center A d| + radius A d ≤ r := by
  have h (z : ℝ) : estimate A ν v d decode z = estimate A ν v d decode 0 := by
    rw [estimate,estimate,experiment_invariance A v hn hd z 0]
  rw [←window_minimax A hd]
  exact forall_congr' fun z => by rw [h z]

/-- Full fields, both caloric second jets and all moving-current
differentials still leave an interval of positive length. Every shift
has the strict first-family ordering for the seven material equations
under exactly the stated shear threshold. -/
theorem wave_fields (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (hs : A.μ < A.K + A.B*d^2) :
    let l := crystal A ν v 0
    let r := crystal A ν v d
    let D := speed A ν v d
    let H := totalHeat A d
    0 < lower A d ∧ lower A d < shockPower A d ∧
    shockPower A d < upper A d ∧ upper A d < H ∧
    (∀ x, Equations l x 0 0 ∧ Equations r x 0 0 ∧ conservative l r x ν D ∧
      normal (thermal r) x ν D - normal (thermal l) x ν D = H) ∧
    (∀ q, lower A d ≤ q ∧ q ≤ upper A d →
      waveAdmissible A ν v d q ∧ ∀ x, Law l r x ν D (H-q) q 0 0 0) ∧
    0 < impedance A d * A.T * window A d ∧
    (∀ decode : Decoder, ∃ q, waveAdmissible A ν v d q ∧
      |q - estimate A ν v d decode 0| = |estimate A ν v d decode 0 - center A d| + radius A d ∧
      impedance A d * A.T * window A d ≤ |q - estimate A ν v d decode 0|) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := stable_fields A v hn hd hu
  refine ⟨h₁,h₂,h₃,h₄,h₅,fun q hq =>
    ⟨wave_realization A v hn hd hu hs hq,(h₆ q hq).2⟩,h₇,fun decode => ?_⟩
  obtain ⟨q,hq,he⟩ := extremal A hd (estimate A ν v d decode 0)
  have h := (endpoint_order A hd).le
  refine ⟨q,wave_realization A v hn hd hu hs ?_,he,?_⟩
  · rcases hq with rfl|rfl
    · exact ⟨le_rfl,h⟩
    exact ⟨h,le_rfl⟩
  exact (radius_floor A hd).2.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans_eq he.symm)

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.all_strengths
#print axioms Kasumi.Impact.CrystalStability.wave_interval
#print axioms Kasumi.Impact.CrystalStability.wave_realization
#print axioms Kasumi.Impact.CrystalStability.response_minimax
#print axioms Kasumi.Impact.CrystalStability.wave_fields
