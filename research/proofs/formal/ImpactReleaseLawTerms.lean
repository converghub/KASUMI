import ImpactReleaseLawPhysical

/-! Separate densities in the physical box. In the release the
viscosity vanishes and the conduction term uses the transverse
temperature gradient only. Elsewhere the plateau formulas apply. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge MeasureTheory

variable (d : Setup) (b : Bool) (a : Fluid) (u x t : ℝ) {z : X}

def fanTerms (z : X) : Fin 4 → ℝ :=
  let T := (Fan.body a u 0 x t).θ z
  let D := T * factor b z
  ![Fan.rho a u (Fan.xi x t z) * drift d (z 0)^2 / D,0,
    transverseK d a u x t b z * (T * (sign b + y b z))^2 / D^2,0]

def term (S : Stack) (c : Fin 4) (z : X) :=
  if inFan S z then fanTerms d b S.water.post S.water.v S.depth S.arrive z c
  else Film.Second.term d b S c z

theorem fan_split (i : Bool) (ht : t < z 0) (hc : 0 < Fan.C a u (Fan.xi x t z)) :
    (∑ c, fanTerms d b a u x t z c) = production d a u x t b i z := by
  rw [Fin.sum_univ_four,production,viscous,drag_heat,temp_dx d a u x t b i ht hc,neg_sq]
  simp [fanTerms,branch]

theorem fan_nonneg (c : Fin 4) (hc : 0 < Fan.C a u (Fan.xi x t z))
    (hy : z 2 ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ fanTerms d b a u x t z c := by
  fin_cases c
  · exact div_nonneg (mul_nonneg (Fan.rho_pos a u hc).le (sq_nonneg _))
      (temp_pos d a u x t b false hc hy).le
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (transverse_nonneg d a u x t b hc hy) (sq_nonneg _)) (sq_nonneg _)
  exact le_rfl

theorem fan_measurable (c : Fin 4) : Measurable (fun z => fanTerms d b a u x t z c) := by
  have hρ : Measurable (fun z => Fan.rho a u (Fan.xi x t z)) := by
    unfold Fan.rho Fan.ratio Fan.C Fan.xi
    fun_prop
  have hP : Measurable (fun z => Fan.P a u (Fan.xi x t z)) := by
    unfold Fan.P Fan.ratio Fan.C Fan.xi
    fun_prop
  have hf := (factor_smooth b).continuous.measurable
  have hy := (y_smooth b).continuous.measurable
  have hd := (drift_smooth d).continuous.measurable
  fin_cases c <;> simp only [fanTerms,transverseK,Fan.body] <;> simp <;> fun_prop

theorem sector_measurable (S : Stack) : MeasurableSet {z | inFan S z} := by
  unfold inFan pos
  exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    ((measurableSet_lt (by fun_prop) (measurable_pi_apply 1)).inter
      (measurableSet_le (measurable_pi_apply 1) (by fun_prop)))

theorem term_measurable (S : Stack) (c : Fin 4) : Measurable (term d b S c) :=
  Measurable.ite (sector_measurable S) (fan_measurable d b _ _ _ _ c)
    (Film.Second.term_measurable d b S c)

variable {S : Stack} (w : Window S)

theorem term_nonneg (ho : S.Oriented) (hn : Expanding S) (ht : d.start ≤ w.start)
    (c : Fin 4) (hz : z ∈ w.box) : 0 ≤ term d b S c z := by
  unfold term
  split
  · rename_i hf
    exact fan_nonneg d b _ _ _ _ c (selected_sound w hn hz hf) hz.2.2.1
  exact Film.Second.term_nonneg d b S ho c z (ht.trans hz.1.1) hz.2.2.1

theorem decompose (i : Bool) (hn : Expanding S) (hz : z ∈ w.box) :
    (∑ c, term d b S c z) = rate d w b i z := by
  rw [←physical_rate d w b i hn hz]
  have he := congrArg Prod.snd (tile_selection d w b i hn hz 0)
  by_cases hf : inFan S z
  · simp only [if_pos hf,Film.Second.observe,expansion,fanTile,Film.Second.cell,fanRate,if_pos hf.1] at he
    simp only [term,if_pos hf,he]
    exact fan_split d b _ _ _ _ i hf.1 (selected_sound w hn hz hf)
  simp only [if_neg hf,Film.Second.observe] at he
  simp only [term,if_neg hf,he,Film.Second.physical_rate d w b i z hz.2.2.1]
  exact Film.Second.decompose d b w i z hz.2.2.1

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.fan_split
#print axioms Kasumi.Impact.Film.Release.Second.fan_nonneg
#print axioms Kasumi.Impact.Film.Release.Second.fan_measurable
#print axioms Kasumi.Impact.Film.Release.Second.sector_measurable
#print axioms Kasumi.Impact.Film.Release.Second.term_measurable
#print axioms Kasumi.Impact.Film.Release.Second.term_nonneg
#print axioms Kasumi.Impact.Film.Release.Second.decompose
