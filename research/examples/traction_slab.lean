import free_body

/-! A flat solid--liquid interface in a three-dimensional material body.
The band estimates are in reference coordinates. The test width is not
required to divide any mesh size. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled Set MeasureTheory Metric
open scoped NNReal

structure Slab (b : Body) : Prop where
  lower : ∀ᵐ x ∂b.shear, x 1 ≤ 0
  core : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ (b.shear {x | -δ/2 ≤ x 1 ∧ x 1 ≤ 0}).toReal
  band : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (b.mass {x | |x 1| ≤ 5*δ}).toReal ≤ 256*δ

/-- The material with label height at most zero is solid. The liquid
occupies the next half unit of height and gas occupies the remainder. -/
def threePhase : Body where
  region := closedBall (0 : Vec) 1
  compact := isCompact_closedBall _ _
  full := by rw [interior_closedBall _ one_ne_zero,closure_ball _ one_ne_zero]
  water := {x | x 1 ≤ 1/2}
  object := {x | x 1 ≤ 0}
  wet := measurableSet_le (measurable_pi_apply _) measurable_const
  hard := measurableSet_le (measurable_pi_apply _) measurable_const
  liquidExtra := 1
  solidExtra := 1
  rigidity := 1
  pressure := 1
  positive := one_pos

def prism (s₀ s₁ s₂ : Set ℝ) : Set Vec := Set.univ.pi ![s₀,s₁,s₂]

theorem mem_prism {s₀ s₁ s₂ : Set ℝ} {x : Vec} :
    x ∈ prism s₀ s₁ s₂ ↔ x 0 ∈ s₀ ∧ x 1 ∈ s₁ ∧ x 2 ∈ s₂ := by
  rw [prism,mem_univ_pi]
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h₀,h₁,h₂⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂

theorem prism_volume (s₀ s₁ s₂ : Set ℝ) :
    volume (prism s₀ s₁ s₂) = volume s₀ * volume s₁ * volume s₂ := by
  rw [prism,volume_pi_pi,Fin.prod_univ_three]
  rfl

def slice (s : Set ℝ) : Set Vec := prism (Icc (-1) 1) s (Icc (-1) 1)

theorem mem_slice {s : Set ℝ} {x : Vec} :
    x ∈ slice s ↔ x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ s ∧ x 2 ∈ Icc (-1) 1 := mem_prism

theorem mem_cube {x : Vec} : x ∈ threePhase.region ↔
    x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1 ∧ x 2 ∈ Icc (-1) 1 := by
  change x ∈ closedBall (0 : Vec) 1 ↔ _
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [mem_Icc,Real.norm_eq_abs,abs_le]
  exact ⟨fun h => ⟨h 0,h 1,h 2⟩,fun ⟨a,b,c⟩ i => by fin_cases i <;> assumption⟩

theorem slice_volume (s : Set ℝ) :
    volume (slice s) = 2 * volume s * 2 := by
  rw [slice,prism_volume]
  norm_num [Real.volume_Icc]

theorem slice_volume_real (s : Set ℝ) :
    (volume (slice s)).toReal = 4 * (volume s).toReal := by
  rw [slice_volume,ENNReal.toReal_mul,ENNReal.toReal_mul]
  norm_num
  ring

theorem three_volumes :
    (volume threePhase.solid).toReal = 4 ∧
    (volume threePhase.liquid).toReal = 2 ∧
    (volume threePhase.gas).toReal = 2 := by
  have hs : threePhase.solid = slice (Icc (-1) 0) := by
    ext x
    change x ∈ threePhase.region ∩ {x : Vec | x 1 ≤ 0} ↔ _
    rw [mem_inter_iff,mem_cube,mem_setOf_eq,mem_slice]
    exact ⟨fun ⟨⟨a,⟨b,_⟩,c⟩,d⟩ => ⟨a,⟨b,d⟩,c⟩,
      fun ⟨a,⟨b,d⟩,c⟩ => ⟨⟨a,⟨b,d.trans zero_le_one⟩,c⟩,d⟩⟩
  have hl : threePhase.liquid = slice (Ioc 0 (1/2)) := by
    ext x
    change x ∈ (threePhase.region ∩ {x : Vec | x 1 ≤ 1/2}) \ {x | x 1 ≤ 0} ↔ _
    simp only [mem_diff,mem_inter_iff,mem_cube,mem_setOf_eq,not_le,mem_slice]
    exact ⟨fun ⟨⟨⟨a,_,c⟩,d⟩,b⟩ => ⟨a,⟨b,d⟩,c⟩,
      fun ⟨a,⟨b,d⟩,c⟩ => ⟨⟨⟨a,⟨by linarith,by linarith⟩,c⟩,d⟩,b⟩⟩
  have hg : threePhase.gas = slice (Ioc (1/2) 1) := by
    ext x
    change x ∈ threePhase.region \ ({x : Vec | x 1 ≤ 1/2} ∪ {x | x 1 ≤ 0}) ↔ _
    simp only [mem_diff,mem_union,mem_cube,mem_setOf_eq,not_or,not_le,mem_slice]
    exact ⟨fun ⟨⟨a,⟨_,d⟩,c⟩,b,_⟩ => ⟨a,⟨b,d⟩,c⟩,
      fun ⟨a,⟨b,d⟩,c⟩ => ⟨⟨a,⟨by linarith,d⟩,c⟩,b,by linarith⟩⟩
  rw [hs,hl,hg,slice_volume_real,slice_volume_real,slice_volume_real,
    Real.volume_Icc, Real.volume_Ioc,Real.volume_Ioc]
  norm_num

theorem shear_eq : threePhase.shear = volume.restrict threePhase.solid := by
  rw [Body.shear,show threePhase.rigidity = 1 by rfl,one_smul,Body.vol,
    Measure.restrict_restrict' threePhase.compact.measurableSet,
    inter_eq_self_of_subset_left (show threePhase.solid ⊆ threePhase.region from inter_subset_left)]

theorem shear_band {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1) :
    (threePhase.shear {x | -δ/2 ≤ x 1 ∧ x 1 ≤ 0}).toReal = 2*δ := by
  have hs : MeasurableSet threePhase.solid := threePhase.compact.measurableSet.inter threePhase.hard
  rw [shear_eq,Measure.restrict_apply' hs]
  have h : {x : Vec | -δ/2 ≤ x 1 ∧ x 1 ≤ 0} ∩ threePhase.solid = slice (Icc (-δ/2) 0) := by
    ext x
    rw [mem_inter_iff,mem_setOf_eq,Body.solid,mem_inter_iff,mem_cube,mem_slice]
    exact ⟨fun ⟨h,⟨a,_,c⟩,_⟩ => ⟨a,h,c⟩,
      fun ⟨a,⟨b,d⟩,c⟩ => ⟨⟨b,d⟩,⟨a,⟨by linarith,d.trans zero_le_one⟩,c⟩,d⟩⟩
  rw [h,slice_volume_real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  ring

theorem mass_band_at (z : ℝ) {δ : ℝ} (hd : 0 < δ) :
    (threePhase.mass {x | |z - x 1| ≤ 5*δ}).toReal ≤ 120*δ := by
  let s : Set Vec := {x | |z - x 1| ≤ 5*δ}
  let I := Icc (z-5*δ) (z+5*δ)
  have hv : threePhase.vol s ≤ volume (slice I) := by
    rw [Body.vol,Measure.restrict_apply' threePhase.compact.measurableSet]
    refine measure_mono fun x hx => ?_
    obtain ⟨a,_,c⟩ := mem_cube.mp hx.2
    obtain ⟨l,u⟩ := abs_le.mp (show |z - x 1| ≤ 5*δ from hx.1)
    exact mem_slice.mpr ⟨a,⟨by linarith,by linarith⟩,c⟩
  have hfin : volume (slice I) ≠ ⊤ := by
    dsimp only [I]
    rw [slice_volume,Real.volume_Icc]
    finiteness
  have hmass : threePhase.mass s ≤ volume (slice I) + volume (slice I) + volume (slice I) := by
    rw [Body.mass,show threePhase.solidExtra = 1 by rfl,show threePhase.liquidExtra = 1 by rfl,
      one_smul,one_smul,Measure.add_apply,Measure.add_apply]
    exact add_le_add (add_le_add hv ((Measure.restrict_le_self s).trans hv))
      ((Measure.restrict_le_self s).trans hv)
  refine (ENNReal.toReal_mono (by finiteness) hmass).trans ?_
  dsimp only [I]
  rw [ENNReal.toReal_add (by finiteness) hfin,ENNReal.toReal_add hfin hfin,slice_volume_real,
    Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  linarith

theorem mass_band {δ : ℝ} (hd : 0 < δ) :
    (threePhase.mass {x | |x 1| ≤ 5*δ}).toReal ≤ 120*δ := by
  simpa only [zero_sub,abs_neg] using mass_band_at 0 hd

theorem three_slab : Slab threePhase := by
  constructor
  · rw [shear_eq]
    have hs : MeasurableSet threePhase.solid := threePhase.compact.measurableSet.inter threePhase.hard
    exact (ae_restrict_mem hs).mono fun _ h => h.2
  · intro δ hd hδ
    rw [shear_band hd hδ]
    linarith
  · intro δ hd _
    exact (mass_band hd).trans (by linarith)

theorem inside_interval {a r : ℝ} (ha : a ∈ Icc (-1) 1) (hr : 0 < r) :
    ∃ s : Set ℝ, 0 < (volume s).toReal ∧
      ∀ u ∈ s, u ∈ Icc (-1) 1 ∧ dist u a < r := by
  obtain ⟨ha₁,ha₂⟩ := ha
  have hlen : max (-1) (a-r/2) < min 1 (a+r/2) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    constructor <;> constructor <;> linarith
  refine ⟨Icc (max (-1) (a-r/2)) (min 1 (a+r/2)),?_,?_⟩
  · rw [Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hlen.le)]
    exact sub_pos.mpr hlen
  · rintro u ⟨h,k⟩
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    obtain ⟨k₁,k₂⟩ := le_min_iff.mp k
    refine ⟨⟨h₁,k₁⟩,?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith

/-- A one-sided normal interval of length δ/2 inside the solid suffices
for a linear lower bound even when a lateral cube face clips the ball. -/
theorem core_of_interval (p : Vec) (hp : p ∈ threePhase.region) (r : ℝ) (hr : 0 < r)
    (f : ℝ → ℝ) (h : ∀ δ : ℝ, 0 < δ → δ ≤ min 1 r → ∃ a : ℝ, ∀ y ∈ Icc a (a+δ/2),
      y ∈ Icc (-1) 0 ∧ dist y (p 1) < r ∧ -δ/2 ≤ f y ∧ f y ≤ 0) :
    ∃ k : ℝ, 0 < k ∧ ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      k*δ ≤ (threePhase.shear {x | x ∈ Metric.ball p r ∧ -δ/2 ≤ f (x 1) ∧ f (x 1) ≤ 0}).toReal := by
  obtain ⟨h₀,_,h₂⟩ := mem_cube.mp hp
  obtain ⟨A,hA,hx⟩ := inside_interval h₀ hr
  obtain ⟨C,hC,hz⟩ := inside_interval h₂ hr
  refine ⟨(volume A).toReal * (volume C).toReal / 2,by positivity,
    min 1 r,lt_min one_pos hr,?_⟩
  intro δ hd hδ
  obtain ⟨u,hu⟩ := h δ hd hδ
  let S : Set Vec := {x | x ∈ Metric.ball p r ∧ -δ/2 ≤ f (x 1) ∧ f (x 1) ≤ 0}
  have hs : MeasurableSet threePhase.solid := threePhase.compact.measurableSet.inter threePhase.hard
  have hsub : prism A (Icc u (u+δ/2)) C ⊆ S ∩ threePhase.solid := by
    intro x hm
    obtain ⟨a,m,c⟩ := mem_prism.mp hm
    obtain ⟨⟨l,t⟩,md,b,d⟩ := hu _ m
    obtain ⟨ax,ad⟩ := hx _ a
    obtain ⟨cx,cd⟩ := hz _ c
    refine ⟨⟨?_,b,d⟩,mem_cube.mpr ⟨ax,⟨l,t.trans zero_le_one⟩,cx⟩,t⟩
    rw [mem_ball,dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · exact ad
    · exact md
    · exact cd
  have hle : volume (prism A (Icc u (u+δ/2)) C) ≤ threePhase.shear S := by
    rw [shear_eq,Measure.restrict_apply' hs]
    exact measure_mono hsub
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) hle)
  rw [prism_volume,ENNReal.toReal_mul,ENNReal.toReal_mul,Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  exact le_of_eq (by ring)

/-- Every ball about a point of the interface sees a positive area of
solid labels, including when the point lies on a cube edge. -/
theorem three_core (p : Vec) (hp : p ∈ threePhase.region) (hy : p 1 = 0)
    (r : ℝ) (hr : 0 < r) :
    ∃ k : ℝ, 0 < k ∧ ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      k*δ ≤ (threePhase.shear {x | x ∈ Metric.ball p r ∧ -δ/2 ≤ x 1 ∧ x 1 ≤ 0}).toReal := by
  apply core_of_interval p hp r hr id
  intro δ hd hδ
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hδ
  refine ⟨-δ/2,?_⟩
  rintro y ⟨l,u⟩
  rw [hy,Real.dist_eq,abs_lt]
  simp only [id_eq]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,l,by linarith⟩

/-- Signed coordinate increasing outward across the lower solid face. -/
def floorLevel (x : Vec) : ℝ := -1 - x 1

theorem floor_lower : ∀ᵐ x ∂threePhase.shear, floorLevel x ≤ 0 :=
  threePhase.shear_inside.mono fun _ h => sub_nonpos.mpr (mem_cube.mp h).2.1.1

theorem floor_band (δ : ℝ) (hd : 0 < δ) (_hu : δ ≤ 1) :
    (threePhase.mass {x | |floorLevel x| ≤ 5*δ}).toReal ≤ 256*δ := by
  exact (mass_band_at (-1) hd).trans (by linarith)

theorem floor_core (p : Vec) (hp : p ∈ threePhase.region) (hy : p 1 = -1)
    (r : ℝ) (hr : 0 < r) :
    ∃ k : ℝ, 0 < k ∧ ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      k*δ ≤ (threePhase.shear
        {x | x ∈ Metric.ball p r ∧ -δ/2 ≤ floorLevel x ∧ floorLevel x ≤ 0}).toReal := by
  apply core_of_interval p hp r hr (fun y => -1-y)
  intro δ hd hδ
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hδ
  refine ⟨-1,?_⟩
  rintro y ⟨l,u⟩
  rw [hy,Real.dist_eq,abs_lt]
  exact ⟨⟨l,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end Kasumi.FreeBoundary.Traction
end

#print axioms Kasumi.FreeBoundary.Traction.mem_prism
#print axioms Kasumi.FreeBoundary.Traction.prism_volume
#print axioms Kasumi.FreeBoundary.Traction.mem_slice
#print axioms Kasumi.FreeBoundary.Traction.mem_cube
#print axioms Kasumi.FreeBoundary.Traction.slice_volume
#print axioms Kasumi.FreeBoundary.Traction.slice_volume_real
#print axioms Kasumi.FreeBoundary.Traction.three_volumes
#print axioms Kasumi.FreeBoundary.Traction.shear_eq
#print axioms Kasumi.FreeBoundary.Traction.shear_band
#print axioms Kasumi.FreeBoundary.Traction.mass_band_at
#print axioms Kasumi.FreeBoundary.Traction.mass_band
#print axioms Kasumi.FreeBoundary.Traction.three_slab
#print axioms Kasumi.FreeBoundary.Traction.inside_interval
#print axioms Kasumi.FreeBoundary.Traction.core_of_interval
#print axioms Kasumi.FreeBoundary.Traction.three_core
#print axioms Kasumi.FreeBoundary.Traction.floor_lower
#print axioms Kasumi.FreeBoundary.Traction.floor_band
#print axioms Kasumi.FreeBoundary.Traction.floor_core
