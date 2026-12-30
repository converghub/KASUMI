import ImpactSecondZones

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! The four volume contributions, in order, are drag, liquid viscosity,
Fourier conduction and solid viscosity. The two constituents have
the same production density even though their velocities differ. -/

variable (d : Setup) (b : Bool)

def wetTerms (A : Fluid) (z : X) : Fin 4 → ℝ :=
  let T := baseTemp A * factor b z
  ![A.ρ * drift d (z 0)^2 / T, A.ρ * fluidRate d / T,
    conductivity d A b z * (baseTemp A * (sign b + y b z))^2 / T^2, 0]

def dryTerm (A : Solid.Material) (v : ℝ) (z : X) :=
  (A.ρ / Solid.stretchRatio A v) * solidRate d / (A.e + rising d (z 0))

def term (S : Stack) (c : Fin 4) (z : X) :=
  if S.material z = .liquid then wetTerms d b (liquidZone S z).1 z c
  else if S.material z = .solid then
    if c = 3 then dryTerm d S.solid (solidZone S z) z else 0
  else 0

theorem wet_gradient (A : Fluid) (u : ℝ) (i : Bool) (z : X) :
    (∑ j : Axis, (dx j.succ (wet d A u b i).θ z)^2) =
      (baseTemp A * (sign b + y b z))^2 := by
  rw [wet_temp_square,wet_temp_dx]
  simp [basis]

theorem wet_split (A : Fluid) (u : ℝ) (i : Bool) (z : X) :
    (∑ c, wetTerms d b A z c) = wetProduction d A u b i z := by
  simp only [wetProduction,wet_drag,wet_loss,wet_gradient,Fin.sum_univ_four,wetTerms]
  change _ + _ + _ + 0 = (A.ρ * fluidRate d + A.ρ * drift d (z 0)^2) /
    (baseTemp A * factor b z) + _
  simp [wet]
  ring

theorem wet_terms_pos (A : Fluid) (z : X) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1)
    {c : Fin 4} (hc : c ≠ 3) : 0 < wetTerms d b A z c := by
  have h := mul_pos (baseTemp_pos A) (factor_pos b z hz)
  have e := wet_temp_gradient d A 0 b false z hz
  rw [wet_gradient] at e
  fin_cases c
  · exact div_pos (mul_pos A.density (sq_pos_of_pos (drift_pos d (z 0)))) h
  · exact div_pos (mul_pos A.density (fluid_pos d)) h
  · exact div_pos (mul_pos (conductivity_pos d A b z hz) e) (sq_pos_of_pos h)
  exact False.elim (hc rfl)

theorem dry_term_pos (S : Stack) (ho : S.Oriented) (z : X) (ht : d.start ≤ z 0) :
    0 < dryTerm d S.solid (solidZone S z) z :=
  div_pos (mul_pos (div_pos S.solid.density (Solid.ratio_pos _ (zone_speed S ho z)))
    (solid_pos d)) (temperature d S.solid (solidZone S z) false z ht)

theorem term_nonneg (S : Stack) (ho : S.Oriented) (c : Fin 4) (z : X)
    (ht : d.start ≤ z 0) (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ term d b S c z := by
  unfold term
  split
  · by_cases hc : c = 3
    · rw [hc]
      exact le_rfl
    exact (wet_terms_pos d b _ _ hz hc).le
  split_ifs <;> first | exact le_rfl | exact (dry_term_pos d S ho z ht).le

theorem decompose {S : Stack} (w : Window S) (i : Bool) (z : X)
    (hz : z 2 ∈ Set.Icc (0 : ℝ) 1) :
    (∑ c, term d b S c z) = rate d w b i z := by
  have hg : (liquidZone S z).1.g = S.liquid.g := by
    unfold liquidZone
    split_ifs <;> first | rfl | exact S.water.out_g S.load
  rw [rate]
  cases hm : S.material z with
  | gas => simp [term,hm,localRate]
  | liquid =>
    have e := congrArg Prod.snd (liquid_value d b i S _ (liquidZone S z).2 0 0
      (still 0) (still 0) 0 z hz hg)
    simp only [observe,liquid,cell,value] at e
    simp only [term,hm,if_true,(zones d w b i z).1 hm,←e]
    exact wet_split d b _ _ _ _
  | solid =>
    rw [(zones d w b i z).2 hm]
    simp only [localRate,plate_loss]
    simp [term,hm,dryTerm,plate]

theorem term_measurable (S : Stack) (c : Fin 4) : Measurable (term d b S c) := by
  have hρ := liquid_measurable S Fluid.ρ
  have hθ := liquid_measurable S baseTemp
  have hJ := solid_measurable S (Solid.stretchRatio S.solid)
  have hf := (factor_smooth b).continuous.measurable
  have hy := (y_smooth b).continuous.measurable
  have hd := (drift_smooth d).continuous.measurable
  refine Measurable.ite (material_measurable S .liquid) ?_
    (Measurable.ite (material_measurable S .solid) ?_ measurable_const)
  · fin_cases c <;> simp only [wetTerms,conductivity] <;> simp <;> fun_prop
  by_cases hc : c = 3
  · simp only [if_pos hc,dryTerm,rising]
    fun_prop
  simp only [if_neg hc]
  exact measurable_const

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.wet_gradient
#print axioms Kasumi.Impact.Film.Second.wet_split
#print axioms Kasumi.Impact.Film.Second.wet_terms_pos
#print axioms Kasumi.Impact.Film.Second.dry_term_pos
#print axioms Kasumi.Impact.Film.Second.term_nonneg
#print axioms Kasumi.Impact.Film.Second.decompose
#print axioms Kasumi.Impact.Film.Second.term_measurable
