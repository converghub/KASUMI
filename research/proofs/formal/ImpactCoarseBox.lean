import ImpactCoarseMerge

/-! Exact transverse integrals on physical rectangular cells. A uniform
shear on a cell of height H has unresolved energy m (K H)^2 / 24, with
the same coefficient on the two pieces of a cut cell. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory

structure Base where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  low : 0 ≤ a
  tall : a ≤ b
  high : b ≤ 1
  near : 0 ≤ c
  deep : c ≤ d
  far : d ≤ 1

variable (B : Base) {l x r : ℝ}

def height := B.b-B.a
def area := height B * (B.d-B.c)
def midpoint := (B.a+B.b)/2
def crossSection := {p : Vec | p 1 ∈ Set.Icc B.a B.b ∧ p 2 ∈ Set.Icc B.c B.d}
def box (l r : ℝ) := (slab l r).restrict (crossSection B)

theorem box_join (hl : l ≤ x) (hr : x ≤ r) :
    box B l r = box B l x + box B x r := by
  rw [box,slab_join hl hr,Measure.restrict_add]
  rfl

theorem box_sub : box B l r ≤ slab l r := Measure.restrict_le_self

theorem box_set (l r : ℝ) :
    box B l r = volume.restrict (Set.Icc ![l,B.a,B.c] ![r,B.b,B.d]) := by
  have hm : MeasurableSet (crossSection B) :=
    (measurableSet_Icc.preimage (measurable_pi_apply _)).inter
      (measurableSet_Icc.preimage (measurable_pi_apply _))
  rw [box,slab,Measure.restrict_restrict hm]
  congr 1
  ext p
  rw [Set.mem_inter_iff,footprint_iff]
  constructor
  · rintro ⟨⟨hy,hz⟩,hx,_⟩
    constructor <;> intro i <;> fin_cases i
    · exact hx.1
    · exact hy.1
    · exact hz.1
    · exact hx.2
    · exact hy.2
    · exact hz.2
  rintro ⟨ha,hb⟩
  exact ⟨⟨⟨ha 1,hb 1⟩,ha 2,hb 2⟩,⟨ha 0,hb 0⟩,
    ⟨B.low.trans (ha 1),(hb 1).trans B.high⟩,B.near.trans (ha 2),(hb 2).trans B.far⟩

theorem box_volume (hl : l ≤ r) : (box B l r).real Set.univ = (r-l) * area B := by
  simp [box_set,Measure.real,Real.volume_Icc_pi,Fin.prod_univ_three,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hl),ENNReal.toReal_ofReal (sub_nonneg.mpr B.tall),
    ENNReal.toReal_ofReal (sub_nonneg.mpr B.deep),area,height,mul_assoc]

theorem box_y (hl : l ≤ r) (g : ℝ → ℝ) :
    (∫ p, g (p 1) ∂box B l r) = (r-l) * (B.d-B.c) * ∫ y in B.a..B.b, g y := by
  let E : ℝ × (Fin 2 → ℝ) ≃ᵐ Vec :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm
  have hp : MeasurePreserving E :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm _
  have hs : E ⁻¹' Set.Icc ![l,B.a,B.c] ![r,B.b,B.d] =
      Set.Icc B.a B.b ×ˢ Set.Icc ![l,B.c] ![r,B.d] := by
    ext p
    rw [Set.mem_preimage,Set.mem_prod]
    constructor
    · rintro ⟨ha,hb⟩
      refine ⟨⟨ha 1,hb 1⟩,?_,?_⟩ <;> intro i <;> fin_cases i
      · exact ha 0
      · exact ha 2
      · exact hb 0
      · exact hb 2
    rintro ⟨hy,ha,hb⟩
    constructor <;> intro i <;> fin_cases i
    · exact ha 0
    · exact hy.1
    · exact ha 1
    · exact hb 0
    · exact hy.2
    · exact hb 1
  rw [box_set,←hp.setIntegral_preimage_emb E.measurableEmbedding,hs,Measure.volume_eq_prod,
    ←Measure.prod_restrict,intervalIntegral.integral_of_le B.tall,←integral_Icc_eq_integral_Ioc]
  change (∫ p : ℝ × (Fin 2 → ℝ), g p.1 ∂(volume.restrict (Set.Icc B.a B.b)).prod
    (volume.restrict (Set.Icc ![l,B.c] ![r,B.d]))) = _
  rw [integral_fun_fst]
  simp [Measure.real,Real.volume_Icc_pi,Fin.prod_univ_two,ENNReal.toReal_ofReal
    (sub_nonneg.mpr hl),ENNReal.toReal_ofReal (sub_nonneg.mpr B.deep)]

theorem linear_average (K c : ℝ) :
    (∫ y in B.a..B.b, K*y+c) = height B * (K*midpoint B+c) := by
  have hf (y : ℝ) : HasDerivAt (fun z => K*z^2/2+c*z) (K*y+c) y := by
    apply (((((hasDerivAt_id' y).pow 2).const_mul K).div_const 2).add
      ((hasDerivAt_id' y).const_mul c)).congr_deriv
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold height midpoint
  ring

theorem square_average (K c : ℝ) :
    (∫ y in B.a..B.b, (K*y+c-(K*midpoint B+c))^2) = height B * (K*height B)^2 / 12 := by
  have hf (y : ℝ) : HasDerivAt (fun z => K^2*(z-midpoint B)^3/3)
      ((K*y+c-(K*midpoint B+c))^2) y := by
    apply (((((hasDerivAt_id' y).sub_const (midpoint B)).pow 3).const_mul (K^2)).div_const
      3).congr_deriv
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold height midpoint
  ring

variable {f : Frame} {ρ K c : ℝ}

theorem shear_cell (hl : l ≤ r) (h : Moments f (box B l r))
    (hd : ∀ᵐ p ∂box B l r, f.ρ p = ρ)
    (hv : ∀ᵐ p ∂box B l r, f.v 2 p = K*p 1+c) :
    massCell f (box B l r) = ρ * ((r-l) * area B) ∧
    massCell f (box B l r) * (mean f (box B l r) 2 - (K*midpoint B+c)) = 0 ∧
    variance f (box B l r) 2 = massCell f (box B l r) * (K*height B)^2 / 24 := by
  have hm := constant_mass hd
  rw [box_volume B hl] at hm
  have hu : massCell f (box B l r) * (mean f (box B l r) 2 - (K*midpoint B+c)) = 0 := by
    have he : impulse f 2 =ᵐ[box B l r] fun p => ρ*(K*p 1+c) := by
      filter_upwards [hd,hv] with p hp hq
      rw [impulse,hp,hq]
    rw [mul_sub,momentum_exact h,integral_congr_ae he,integral_const_mul,
      box_y B hl (fun y => K*y+c),linear_average,hm,area]
    ring
  refine ⟨hm,hu,?_⟩
  have he : centered f 2 (K*midpoint B+c) =ᵐ[box B l r]
      fun p => ρ*(K*p 1+c-(K*midpoint B+c))^2/2 := by
    filter_upwards [hd,hv] with p hp hq
    rw [centered,hp,hq]
  have hs := parallel_axis h 2 (K*midpoint B+c)
  rw [integral_congr_ae he,integral_div,integral_const_mul,
    box_y B hl (fun y => (K*y+c-(K*midpoint B+c))^2),square_average,
    show massCell f (box B l r) * (mean f (box B l r) 2 - (K*midpoint B+c))^2 = 0 by
      rw [pow_two,←mul_assoc,hu,zero_mul],zero_div,add_zero] at hs
  rw [←hs,hm,area]
  ring

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.box_join
#print axioms Kasumi.Impact.Coarse.box_sub
#print axioms Kasumi.Impact.Coarse.box_set
#print axioms Kasumi.Impact.Coarse.box_volume
#print axioms Kasumi.Impact.Coarse.box_y
#print axioms Kasumi.Impact.Coarse.linear_average
#print axioms Kasumi.Impact.Coarse.square_average
#print axioms Kasumi.Impact.Coarse.shear_cell
