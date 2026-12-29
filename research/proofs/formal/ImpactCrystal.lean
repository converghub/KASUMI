import ImpactCrystalElliptic
import ImpactCrystalMinimax

/-! A noiseless inverse problem for a three-dimensional hyperelastic
compression shock. Only the caloric law and entropy labels vary. Even
joint axial strict convexity, rank-one stability at compressed states,
strict dissipation and longitudinal Lax admissibility leave a nonzero
interval of indistinguishable heat splits. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

def SegmentConvex (A : Crystal) (u : Caloric) (d : ℝ) : Prop :=
  ∀ τ s τ' s', Strip A d τ s → Strip A d τ' s' → τ' ≠ τ ∨ s' ≠ s →
    StrictConvexOn ℝ (Set.Icc (0:ℝ) 1) (along (energy A u) τ s (τ'-τ) (s'-s))

def admissible (A : Crystal) (ν v : Vec) (d q : ℝ) : Prop :=
  ∃ u a b, Realization A ν v d q u a b ∧ Strong A ν u d ∧ SegmentConvex A u d

variable (A : Crystal) {ν : Vec} (v : Vec) {d : ℝ}

theorem stable_interval (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    {q : ℝ} (h : lower A d ≤ q ∧ q ≤ upper A d) : admissible A ν v d q := by
  obtain ⟨z,hz,r⟩ := (interval_realization A v hn hd hu q).mpr h
  exact ⟨_,_,_,r,strong A ν hd hu hz,fun _ _ _ _ => segment_convex A hd hz⟩

theorem stable_law {q : ℝ} (h : admissible A ν v d q) :
    possible A ν v d q ∧ 0 < q ∧ q < totalHeat A d ∧ ∀ x,
    Law (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d)
      (totalHeat A d - q) q 0 0 0 := by
  obtain ⟨u,a,b,r,_⟩ := h
  refine ⟨compatible_possible A v ⟨u,a,b,r⟩,r.shock,sub_pos.mp r.compression,fun x => ?_⟩
  obtain ⟨hf,_,hc,hq⟩ := r.fields x
  rw [←hc,←hq]
  exact .solid hf

theorem stable_risk (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1) (y : ℝ) :
    ∃ q, admissible A ν v d q ∧
      |q-y| = |y-center A d| + radius A d ∧
      impedance A d * A.T * window A d ≤ |q-y| := by
  obtain ⟨q,hq,he⟩ := extremal A hd y
  have h := (endpoint_order A hd).le
  refine ⟨q,stable_interval A v hn hd hu ?_,he,?_⟩
  · rcases hq with rfl|rfl
    · exact ⟨le_rfl,h⟩
    exact ⟨h,le_rfl⟩
  exact (radius_floor A hd).2.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans_eq he.symm)

/-- A single pair of body fields and shock geometry. The data consist of
the entire observed fields, but exclude the off-trace constitutive law
and entropy labels. The interval is exact for the window of shifts. For
the larger admissible class we assert containment and a risk lower bound. -/
theorem stable_fields (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1) :
    let l := crystal A ν v 0
    let r := crystal A ν v d
    let D := speed A ν v d
    let H := totalHeat A d
    0 < lower A d ∧ lower A d < shockPower A d ∧
    shockPower A d < upper A d ∧ upper A d < H ∧
    (∀ x, Equations l x 0 0 ∧ Equations r x 0 0 ∧ conservative l r x ν D ∧
      normal (thermal r) x ν D - normal (thermal l) x ν D = H) ∧
    (∀ q, lower A d ≤ q ∧ q ≤ upper A d →
      admissible A ν v d q ∧ ∀ x, Law l r x ν D (H-q) q 0 0 0) ∧
    0 < impedance A d * A.T * window A d ∧
    (∀ decode : Body → Body → Vec → ℝ → ℝ,
      ∃ q, admissible A ν v d q ∧
        impedance A d * A.T * window A d ≤ |q - decode l r ν D|) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := interval_bounds A hd
  refine ⟨h₁,h₂,h₃,h₄,fun x => ?_,fun q hq => ?_,(radius_floor A hd).1,fun decode => ?_⟩
  · obtain ⟨hl,hr,_,_,_,_,hq⟩ := (shock_family A v hn hd hu).2.2 x
    have t := crystal_front A v hn hd hu x
    have hc := ((solid_characterization hn t.left t.right t.potential t.commonW t.commonP
      t.crossing).mp t).1
    exact ⟨hl,hr,hc,hq⟩
  · have h := stable_interval A v hn hd hu hq
    exact ⟨h,(stable_law A v h).2.2.2⟩
  obtain ⟨q,h,_,he⟩ := stable_risk A v hn hd hu
    (decode (crystal A ν v 0) (crystal A ν v d) ν (speed A ν v d))
  exact ⟨q,h,he⟩

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.stable_interval
#print axioms Kasumi.Impact.CrystalStability.stable_law
#print axioms Kasumi.Impact.CrystalStability.stable_risk
#print axioms Kasumi.Impact.CrystalStability.stable_fields
