import ImpactReinforcedLongitudinal

/-! A necessary lower bound for a fixed-entropy reading is obtained
by allowing an entropy variation. The cancelling entropy rate is
explicit and works on each side of the shock independently. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig phase stretchJ factor thermalSquare volumeModulus)
open Interface (Caloric)

theorem axial_zero (p : Fluid) {J : ℝ} (hJ : 0 < J) (h : ℝ) :
    thermalSquare p h (1/J) 0 = (p.g.γ-1) * volumeModulus p J := by
  have hg := sub_pos.mpr p.g.exponent
  rw [thermalSquare,volumeModulus,zero_mul,zero_div]
  have hρ := p.density
  field_simp
  ring

def cancelling (p : Fluid) (h J : ℝ) := (p.g.γ-1) * (1/J) * p.g.cv / h

theorem cancel_square (p : Fluid) {h : ℝ} (hh : 0 < h) (J : ℝ) :
    thermalSquare p h (1/J) (cancelling p h J) = 0 := by
  rw [thermalSquare,cancelling,div_mul_cancel₀ _ hh.ne',
    mul_div_cancel_right₀ _ p.g.capacity.ne',sub_self,zero_pow (by decide),mul_zero]

variable {r : Rig} {S : Material} {w z m : ℝ} {f : ℝ → ℝ} {x : X} (j i : Bool)

theorem axial_rates (h : Twin r w S) (hf : SecondAt f (site r j) z)
    (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2) :
    let Q := reading r j i S f x hx (axial 1) (axial 1)
    Q 0 = relaxed r j z + relaxationGap r j ∧
    Q (cancelling (phase r true j) (factor i x) (stretchJ r j)) = relaxed r j z ∧
    ∀ c, relaxed r j z ≤ Q c := by
  have he (c : ℝ) : reading r j i S f x hx (axial 1) (axial 1) c =
      relaxed r j z + thermalSquare (phase r true j) (factor i x) (1/stretchJ r j) c := by
    rw [rank_formula j i h hf hx hy]
    simp only [axial_form]
    simp [Rail.Armour.volume_rate,axial]
  refine ⟨?_,?_,fun c => ?_⟩
  · rw [he,axial_zero _ (Rail.stretch_pos r j)]
    rfl
  · rw [he,cancel_square _ (Rail.factor_pos i x hx.2.2),add_zero]
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (entropy_modulus_pos _).le (sq_nonneg _))

def TestBound (r : Rig) (S : Material) (f : ℝ → ℝ) (m : ℝ) (j i : Bool) (x : X)
    (hx : x ∈ Rail.domain r.d) :=
  Elliptic (twinBody r S j i) x r.o.ρ (correctedChart (referenceAt r j i x hx) f)
    (label r i x j) m

theorem relaxed_lower (h : Twin r w S) (hf : SecondAt f (site r j) z)
    (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2) (hm : 0 < m) (he : TestBound r S f m j i x hx) :
    m ≤ relaxed r j z := by
  let c := cancelling (phase r true j) (factor i x) (stretchJ r j)
  have hv := he (axial 1) (axial 1) c
  rw [axial_norm,one_pow,one_mul] at hv
  exact (le_mul_of_one_le_right hm.le (le_add_of_nonneg_right (sq_nonneg c))).trans
    (hv.trans_eq (axial_rates j i h hf hx hy).2.1)

theorem axial_strict (h : Twin r w S) (hf : SecondAt f (site r j) z)
    (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2) (hm : 0 < m) (he : TestBound r S f m j i x hx) :
    relaxationGap r j < reading r j i S f x hx (axial 1) (axial 1) 0 := by
  rw [(axial_rates j i h hf hx hy).1]
  exact lt_add_of_pos_left _ (hm.trans_le (relaxed_lower j i h hf hx hy hm he))

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.axial_zero
#print axioms Kasumi.Impact.Atlas.Reinforced.cancel_square
#print axioms Kasumi.Impact.Atlas.Reinforced.axial_rates
#print axioms Kasumi.Impact.Atlas.Reinforced.relaxed_lower
#print axioms Kasumi.Impact.Atlas.Reinforced.axial_strict
