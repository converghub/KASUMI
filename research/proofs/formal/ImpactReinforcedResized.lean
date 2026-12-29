import ImpactReinforcedRelaxed

/-! The original mixed estimate survives negative or positive
changes of the volume curvature as soon as a positive relaxed stiffness
remains. Both shock traces use one weight and one uniform margin. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig phase minStretch stretchJ factor angle tilt)
open Rail.Armour (maxAngle pullFactor certifiedMargin)
open CrystalStability (jacRate)

def resizedMargin (r : Rig) (K : ℝ) :=
  let p := r.material true
  let j := minStretch p
  let M := maxAngle r.d
  combinedMargin (certifiedMargin r.d.k K j 1 M) (pullFactor j M)
    (entropyModulus p) p.g.γ p.g.cv

theorem resized_margin_pos (r : Rig) {K : ℝ} (hk : 0 < K) : 0 < resizedMargin r K :=
  combined_pos (Rail.Armour.explicit_uniform r.d.stiffness hk (Rail.stretch_range _).1
    _ _).2.1 (Rail.Armour.pull_factor_pos _ _) (entropy_modulus_pos _) (r.material true).g.capacity

variable {r : Rig} {S : Material} {w z K : ℝ} {f : ℝ → ℝ} {x : X}

theorem resized_bound (j i : Bool) (h : Twin r w S) (hf : SecondAt f (site r j) z)
    (hK : 0 < K) (hz : K ≤ relaxed r j z) (hw : chartWeight r K ≤ w)
    (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2) :
    TestBound r S f (resizedMargin r K) j i x hx := by
  intro a b c
  change _ ≤ reading r j i S f x hx a b c
  rw [rank_formula j i h hf hx hy]
  let p := r.material true
  let M := maxAngle r.d
  have hj := (Rail.stretch_range p).1
  have hg := Rail.Armour.angle_bound r.d hx (zero_le_one.trans hy)
  obtain ⟨_,hm,hs⟩ := Rail.Armour.explicit_uniform r.d.stiffness hK hj 1 M
  have hv := hs w hw _ (phase_stretch r j) _ hg _ hz a b
  have hn (v : Vec) : 0 ≤ dot v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hc := combined_bound (γ := p.g.γ) hm (Rail.Armour.pull_factor_pos _ _)
    (entropy_modulus_pos p) p.g.capacity (mul_nonneg (hn a) (hn b))
    (rate_bound hj (phase_stretch r j).1 hg a b) (factor_ge i hx.2.2) c
  have he : (phase r true j).g = p.g := by cases j <;> rfl
  apply hc.trans
  apply add_le_add hv
  change _ ≤ entropyModulus (phase r true j) * (c*factor i x/(phase r true j).g.cv -
    ((phase r true j).g.γ-1)*(jacRate (tilt (stretchJ r j) (angle r.d x)) a b / stretchJ r j))^2
  rw [he]
  exact mul_le_mul_of_nonneg_right (phase_entropy r j) (sq_nonneg _)

def coefficient (r : Rig) (Q : Bool → ℝ) (j : Bool) :=
  (Q j - relaxationGap r j - Rail.volumeModulus (phase r true j) (stretchJ r j)) / (r.o.ρ⁻¹)^2

theorem coefficient_spec (r : Rig) (Q : Bool → ℝ) (j : Bool) :
    relaxed r j (coefficient r Q j) = Q j - relaxationGap r j := by
  have hρ : 0 < r.o.ρ := Rail.density_pos r false
  rw [relaxed,coefficient,div_mul_cancel₀ _ (sq_pos_of_pos (inv_pos.mpr hρ)).ne']
  ring

def commonFloor (r : Rig) (Q : Bool → ℝ) :=
  min (Q false - relaxationGap r false) (Q true - relaxationGap r true)

theorem common_floor_pos {Q : Bool → ℝ} (hQ : ∀ j, relaxationGap r j < Q j) :
    0 < commonFloor r Q := lt_min (sub_pos.mpr (hQ false)) (sub_pos.mpr (hQ true))

theorem common_floor_le (r : Rig) (Q : Bool → ℝ) (j : Bool) :
    commonFloor r Q ≤ relaxed r j (coefficient r Q j) := by
  rw [coefficient_spec]
  cases j
  · exact min_le_left _ _
  exact min_le_right _ _

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.resized_margin_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.resized_bound
#print axioms Kasumi.Impact.Atlas.Reinforced.coefficient_spec
#print axioms Kasumi.Impact.Atlas.Reinforced.common_floor_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.common_floor_le
