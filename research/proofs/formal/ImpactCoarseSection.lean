import ImpactCoarseSlab

/-! From physical three-dimensional cell integrals back to the
section functionals of the exact weak solution. No quadrature is
postulated at a fan, nor is the velocity sampled at a cell centre. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory

def snapshot (t : ℝ) (B : X → Body) : Frame where
  ρ := fun p => (B (embed t p)).ρ (embed t p)
  v := fun k p => (B (embed t p)).v (embed t p) k
  U := fun p => Channel.caloric.flow (B (embed t p)) 0 (embed t p)

def potentialDensity (t : ℝ) (B : X → Body) (p : Vec) :=
  let z := embed t p
  (B z).ρ z * (B z).W ((B z).F z)

def observe (t : ℝ) (B : X → Body) (g : Body → Scalar) (p : Vec) :=
  g (B (embed t p)) (embed t p)

def densityAt (j : Channel) (B : Body) := j.flow B 0

theorem space_mass (B : Body) (z : X) : densityAt .density B z = B.ρ z := by
  change B.ρ z * 1 = _
  rw [mul_one]

theorem space_momentum (B : Body) (z : X) (k : Axis) :
    densityAt (.impulse k) B z = B.ρ z * B.v z k := by
  change B.ρ z * 1 * B.v z k - 0 = _
  rw [mul_one,sub_zero]

theorem space_heat (B : Body) (z : X) : densityAt .caloric B z = B.ρ z * B.e z := by
  change B.ρ z * 1 * B.e z + 0 = _
  rw [mul_one,add_zero]

theorem energy_split (t : ℝ) (B : X → Body) :
    observe t B (densityAt .energy) = conserved (snapshot t B) + potentialDensity t B := by
  funext p
  let z := embed t p
  let b := B z
  change total b 0 z = thermal b 0 z + (∑ k, b.ρ z * (b.v z k)^2 / 2) +
    b.ρ z * b.W (b.F z)
  have e (i : Axis) : traction b i 0 z = 0 := rfl
  rw [total_formula]
  simp only [e,zero_mul,Finset.sum_const_zero,sub_zero,kinetic]
  change _ + b.ρ z * 1 * _ = _
  rw [mul_one,mul_add,←Finset.sum_div,←Finset.mul_sum]
  ring

def SmoothPoint (B : Body) (z : X) :=
  0 < B.ρ z ∧ ∀ j : Channel, ContinuousAt (densityAt j B) z

def Good (t : ℝ) : Row → Prop
  | .cell l r B => pos l t ≤ pos r t ∧
      ∀ p ∈ footprint (pos l t) (pos r t), SmoothPoint B (embed t p)
  | .join L R _ _ => Good t L ∧ Good t R ∧ L.east = R.west

def sectionMeasure (t : ℝ) (R : Row) := slab (pos R.west t) (pos R.east t)
def readSection (t : ℝ) (R : Row) (g : Body → Scalar) :=
  R.volume fun l r B => slice t (pos l t) (pos r t) (fun _ => g B)

variable {t : ℝ} {R : Row} {g : Body → Scalar}

theorem good_order (h : Good t R) : pos R.west t ≤ pos R.east t := by
  induction R with
  | cell => exact h.1
  | join L R _ _ ihl ihr =>
    rw [Good] at h
    exact (ihl h.1).trans ((congrArg (fun m => pos m t) h.2.2).le.trans (ihr h.2.1))

theorem join_measure {L : Row} {c q : ℝ} (h : Good t (L.join R c q)) :
    sectionMeasure t (L.join R c q) = sectionMeasure t L + sectionMeasure t R := by
  rw [Good] at h
  have hr := good_order h.2.1
  simp only [sectionMeasure,Row.west,Row.east,←h.2.2] at hr ⊢
  exact slab_join (good_order h.1) hr

theorem west_ae (t : ℝ) (L R : Row) (c q : ℝ) :
    ∀ᵐ p ∂sectionMeasure t L, (L.join R c q).atPoint (embed t p) = L.atPoint (embed t p) := by
  filter_upwards [slab_ae (pos L.west t) (pos L.east t)] with p hp
  exact if_pos hp.2.1

theorem east_ae (t : ℝ) {L R : Row} (c q : ℝ) (e : L.east = R.west) :
    ∀ᵐ p ∂sectionMeasure t R, (L.join R c q).atPoint (embed t p) = R.atPoint (embed t p) := by
  filter_upwards [slab_ae (pos R.west t) (pos R.east t)] with p hp
  have he := hp.1
  rw [←e] at he
  exact if_neg (not_le.mpr he)

theorem section_positive (h : Good t R) :
    ∀ᵐ p ∂sectionMeasure t R, 0 < (snapshot t R.atPoint).ρ p := by
  induction R with
  | cell l r B =>
    filter_upwards [ae_restrict_mem (show MeasurableSet (footprint (pos l t) (pos r t))
      from measurableSet_Icc)] with p hp
    exact (h.2 p hp).1
  | join L R c q ihl ihr =>
    rw [join_measure h,ae_add_measure_iff]
    rw [Good] at h
    constructor
    · filter_upwards [west_ae t L R c q,ihl h.1] with p he hp
      simpa only [snapshot,he] using hp
    filter_upwards [east_ae t c q h.2.2,ihr h.2.1] with p he hp
    simpa only [snapshot,he] using hp

theorem section_integral (h : Good t R)
    (hg : ∀ B z, SmoothPoint B z → ContinuousAt (g B) z) :
    Integrable (observe t R.atPoint g) (sectionMeasure t R) ∧
    (∫ p, observe t R.atPoint g p ∂sectionMeasure t R) = readSection t R g := by
  induction R with
  | cell l r B =>
    have hc : ContinuousOn (fun p => g B (embed t p)) (footprint (pos l t) (pos r t)) :=
      fun p hp => ((hg B _ (h.2 p hp)).comp (embed_cont t).continuousAt).continuousWithinAt
    refine ⟨hc.integrableOn_Icc,?_⟩
    exact slab_change h.1 hc
  | join L R c q ihl ihr =>
    rw [join_measure h]
    rw [Good] at h
    obtain ⟨il,el⟩ := ihl h.1
    obtain ⟨ir,er⟩ := ihr h.2.1
    have fl : observe t (L.join R c q).atPoint g =ᵐ[sectionMeasure t L]
        observe t L.atPoint g := by
      filter_upwards [west_ae t L R c q] with p he
      rw [observe,observe,he]
    have fr : observe t (L.join R c q).atPoint g =ᵐ[sectionMeasure t R]
        observe t R.atPoint g := by
      filter_upwards [east_ae t c q h.2.2] with p he
      rw [observe,observe,he]
    have hl := il.congr fl.symm
    have hr := ir.congr fr.symm
    refine ⟨integrable_add_measure.mpr ⟨hl,hr⟩,?_⟩
    rw [integral_add_measure hl hr,integral_congr_ae fl,integral_congr_ae fr,el,er]
    rfl

theorem channel_section (h : Good t R) (j : Channel) :
    Integrable (observe t R.atPoint (densityAt j)) (sectionMeasure t R) ∧
    (∫ p, observe t R.atPoint (densityAt j) p ∂sectionMeasure t R) =
      R.sectionAt j 1 t := by
  obtain ⟨hi,he⟩ := section_integral (g := densityAt j) h (fun _ _ hp => hp.2 j)
  refine ⟨hi,he.trans ?_⟩
  unfold readSection Row.sectionAt
  congr 1
  funext l r B
  simp only [slice,test,densityAt,Pi.one_apply,one_mul]

theorem space_square (B : Body) (z : X) (k : Axis) (h : SmoothPoint B z) :
    ContinuousAt (fun y => B.ρ y * (B.v y k)^2) z := by
  have hm := h.2 .density
  have hv := h.2 (.impulse k)
  have em : densityAt .density B = B.ρ := funext (space_mass B)
  have ev : densityAt (.impulse k) B = fun y => B.ρ y * B.v y k :=
    funext (fun p => space_momentum B p k)
  rw [em] at hm
  rw [ev] at hv
  have hk := hv.div hm h.1.ne'
  have hn := hm.mul (hk.pow 2)
  apply hn.congr
  filter_upwards [hm.eventually_ne h.1.ne'] with p hp
  change B.ρ p * (B.ρ p * B.v p k / B.ρ p)^2 = _
  rw [mul_div_cancel_left₀ _ hp]

theorem row_moments (h : Good t R) : Moments (snapshot t R.atPoint) (sectionMeasure t R) := by
  refine ⟨?_,fun k => ?_,fun k => ?_,(channel_section h .caloric).1,section_positive h⟩
  · have hi := (channel_section h .density).1
    unfold observe at hi
    simpa only [space_mass,snapshot] using hi
  · have hi := (channel_section h (.impulse k)).1
    unfold observe at hi
    unfold impulse
    simpa only [space_momentum,snapshot] using hi
  exact (section_integral (g := fun B z => B.ρ z * (B.v z k)^2) h
    (fun B z => space_square B z k)).1

theorem row_elastic (h : Good t R) :
    energyCell (snapshot t R.atPoint) (sectionMeasure t R) +
      (∫ p, potentialDensity t R.atPoint p ∂sectionMeasure t R) =
      R.sectionAt .energy 1 t := by
  obtain ⟨hi,he⟩ := channel_section h .energy
  rw [energy_split] at hi he
  have hc := conserved_integrable (row_moments h)
  have hp := hi.sub hc
  rw [add_sub_cancel_left] at hp
  rw [←he,integral_add' hc hp]
  rfl

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.space_mass
#print axioms Kasumi.Impact.Coarse.space_momentum
#print axioms Kasumi.Impact.Coarse.space_heat
#print axioms Kasumi.Impact.Coarse.energy_split
#print axioms Kasumi.Impact.Coarse.good_order
#print axioms Kasumi.Impact.Coarse.join_measure
#print axioms Kasumi.Impact.Coarse.west_ae
#print axioms Kasumi.Impact.Coarse.east_ae
#print axioms Kasumi.Impact.Coarse.section_positive
#print axioms Kasumi.Impact.Coarse.section_integral
#print axioms Kasumi.Impact.Coarse.channel_section
#print axioms Kasumi.Impact.Coarse.space_square
#print axioms Kasumi.Impact.Coarse.row_moments
#print axioms Kasumi.Impact.Coarse.row_elastic
