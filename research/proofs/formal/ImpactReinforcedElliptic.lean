import ImpactReinforcedMaterial
import ImpactReinforcedRank
import ImpactGermElliptic

/-! A uniform lower bound for the actual stored energy of the
loaded sheets in the two rigs. The proof permits replacement of the
caloric chart by any other chart that agrees near the observed state. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig phase angle tilt stretchJ factor entropy thermalEOS)
open Interface.Germ (Agrees rankEnergy)

variable (r : Rig) (j i : Bool)

def mixedMargin := jointMargin r.d (r.material true)

theorem mixed_margin_pos : 0 < mixedMargin r := joint_margin_pos _ _

theorem phase_stretch :
    stretchJ r j ∈ Icc (Rail.minStretch (r.material true)) 1 := by
  cases j
  · exact ⟨(Rail.stretch_range _).2.le,le_rfl⟩
  obtain ⟨h₁,h₂⟩ := Rail.stretch_compressed (r.material true) r.o.rise
  rw [(r.fits true).r] at h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

theorem phase_modulus :
    (r.material true).P * (r.material true).ρ⁻¹ ≤
    Rail.volumeModulus (phase r true j) (stretchJ r j) := by
  cases j
  · delta Rail.phase
    simp [Rail.volumeModulus,stretchJ]
  have h := Rail.modulus_compressed (r.material true) r.o.rise
  rw [(r.fits true).r] at h
  exact h.le

theorem phase_entropy : entropyModulus (r.material true) ≤ entropyModulus (phase r true j) := by
  cases j
  · exact le_rfl
  exact (entropy_modulus_grows (r.material true) r.o.rise).le

theorem phase_mass :
    (phase r true j).ρ * stretchJ r j = (r.material true).ρ := by
  rw [Rail.phase_density,Rail.phase_mass,(r.fits true).density]

theorem phase_reference :
    r.o.ρ⁻¹ * stretchJ r j = (phase r true j).ρ⁻¹ := by
  rw [←Rail.phase_mass r j,Rail.phase_density,mul_inv_rev]
  have hJ := Rail.stretch_pos r j
  rw [mul_right_comm,inv_mul_cancel₀ hJ.ne',one_mul]

theorem factor_ge {x : X} (hx : x 2 < 2) : 1 ≤ factor i x := by
  cases i <;> simp [Rail.factor,Film.sign] <;> linarith

def secondVariation (B : Body) (x : X) (ρ₀ : ℝ) (u : Interface.Caloric) (s : ℝ)
    (a b : Vec) (c : ℝ) :=
  deriv (deriv (rankEnergy B.W ρ₀⁻¹ u (B.F x) s a b c)) 0

def Elliptic (B : Body) (x : X) (ρ₀ : ℝ) (u : Interface.Caloric) (s ε : ℝ) :=
  ∀ (a b : Vec) (c : ℝ), ε * (dot a a * dot b b + c^2) ≤ secondVariation B x ρ₀ u s a b c

theorem elliptic_strict {B : Body} {x : X} {ρ₀ s ε : ℝ} {u : Interface.Caloric}
    (hε : 0 < ε) (h : Elliptic B x ρ₀ u s ε) (a b : Vec) (c : ℝ)
    (hn : (a ≠ 0 ∧ b ≠ 0) ∨ c ≠ 0) : 0 < secondVariation B x ρ₀ u s a b c := by
  apply lt_of_lt_of_le _ (h a b c)
  apply mul_pos hε
  rcases hn with ⟨ha,hb⟩|hc
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (Rail.norm_sq_positive ha) (Rail.norm_sq_positive hb)) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
      (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))) (sq_pos_of_ne_zero hc)

variable {r} {w : ℝ} {x : X}

theorem thermal_bound (hw : weight r ≤ w) (hx : x ∈ Rail.domain r.d) (hy : 0 ≤ x 2)
    {h : ℝ} (hh : 1 ≤ h) :
    Elliptic ((layers r w j).phase i) x r.o.ρ
      (thermalEOS (phase r true j).g (zero_lt_one.trans_le hh))
      (entropy (phase r true j) h) (mixedMargin r) := by
  intro a b c
  have hg : (phase r true j).g = (r.material true).g := by cases j <;> rfl
  have he := mixed r.d (r.material true) (phase r true j) hw (phase_stretch r j)
    (Rail.Armour.angle_bound r.d hx hy) hg (phase_modulus r j) (phase_entropy r j)
    (phase_mass r j) hh a b c
  rw [(r.fits true).density] at he
  have eq : rankEnergy ((layers r w j).phase i).W r.o.ρ⁻¹
      (thermalEOS (phase r true j).g (zero_lt_one.trans_le hh))
      (((layers r w j).phase i).F x) (entropy (phase r true j) h) a b c =
      Rail.Armour.rankLine w (phase r true j) (zero_lt_one.trans_le hh)
        r.d.k (stretchJ r j) (angle r.d x) r.o.ρ a b c := by
    funext t
    rw [rankEnergy,Rail.Armour.rankLine,div_eq_mul_inv,mul_comm r.o.ρ⁻¹]
    rfl
  rw [secondVariation,eq]
  exact he

theorem elliptic (hw : weight r ≤ w) (hx : x ∈ Rail.domain r.d) (hy : 0 ≤ x 2)
    {u : Interface.Caloric}
    (hu : Agrees (thermalEOS (phase r true j).g (Rail.factor_pos i x hx.2.2)) u
      (phase r true j).ρ⁻¹ (entropy (phase r true j) (factor i x))) :
    Elliptic ((layers r w j).phase i) x r.o.ρ u (entropy (phase r true j) (factor i x))
      (mixedMargin r) := by
  have hh : r.o.ρ⁻¹ * jac (((layers r w j).phase i).F x) = (phase r true j).ρ⁻¹ := by
    change r.o.ρ⁻¹ * jac (tilt (stretchJ r j) (angle r.d x)) = _
    rw [Rail.tilt_jac,phase_reference]
  rw [←hh] at hu
  intro a b c
  rw [secondVariation,Interface.Germ.rank_second hu]
  exact thermal_bound j i hw hx hy (factor_ge i hx.2.2) a b c

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.mixed_margin_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.phase_stretch
#print axioms Kasumi.Impact.Atlas.Reinforced.phase_modulus
#print axioms Kasumi.Impact.Atlas.Reinforced.phase_entropy
#print axioms Kasumi.Impact.Atlas.Reinforced.phase_mass
#print axioms Kasumi.Impact.Atlas.Reinforced.phase_reference
#print axioms Kasumi.Impact.Atlas.Reinforced.factor_ge
#print axioms Kasumi.Impact.Atlas.Reinforced.elliptic_strict
#print axioms Kasumi.Impact.Atlas.Reinforced.thermal_bound
#print axioms Kasumi.Impact.Atlas.Reinforced.elliptic
