import ImpactArmourThermal
import ImpactFiberWindow

/-! A single material before and after all finite compression shocks.
The maximum shear is taken over the given drive's entire interval of
positive viscosity. No restriction on the drive or the jump is added. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled PhaseAffine CrystalStability

def Supports (w m k : ℝ) (f : Fluid) (M : ℝ) : Prop :=
  ∀ v ≥ w, ∀ J ∈ Set.Icc (minStretch f) 1, ∀ G : ℝ, |G| ≤ M →
    ∀ L ≥ f.P * f.ρ⁻¹, Coercive v m k L J G

theorem supports {k : ℝ} (hk : 0 < k) (f : Fluid) (M : ℝ) :
    ∃ w m : ℝ, 0 < w ∧ 0 < m ∧ Supports w m k f M :=
  uniform hk (mul_pos f.P_pos (inv_pos.mpr f.density)) (stretch_range f).1 1 M

theorem both_traces {w m k M G : ℝ} {f : Fluid} (hm : 0 < m) (hs : Supports w m k f M)
    {v : ℝ} (hv : w ≤ v) (hg : |G| ≤ M) {δ : ℝ} (hd : 0 < δ) :
    RankStrong v f k 1 G f.ρ ∧
    RankStrong v (f.post δ hd.le) k (f.r δ)⁻¹ G f.ρ := by
  obtain ⟨hj,hu⟩ := stretch_range f
  obtain ⟨hl,hr⟩ := stretch_compressed f hd
  have he : (f.post δ hd.le).ρ * (f.r δ)⁻¹ = f.ρ := by
    change f.ρ * f.r δ * (f.r δ)⁻¹ = f.ρ
    rw [mul_assoc,mul_inv_cancel₀ (f.r_pos hd.le).ne',mul_one]
  exact ⟨rank_strong v f one_pos (mul_one _) hm
      (hs v hv 1 ⟨hu.le,le_rfl⟩ G hg _ (by simp [volumeModulus])),
    rank_strong v _ (hj.trans hl) he hm
      (hs v hv _ ⟨hl.le,hr.le⟩ G hg _ (modulus_compressed f hd).le)⟩

variable (d : Drive) (f : Fluid)

def maxAngle := d.α * (d.ν / d.k) * 2

theorem angle_bound {x : X} (hx : x ∈ domain d) (hy : 0 ≤ x 2) :
    |angle d x| ≤ maxAngle d := by
  have ht := (lt_div_iff₀ d.stiffness).mpr ((mul_comm _ _).trans_lt hx.2.1)
  rw [angle,abs_of_nonneg (mul_nonneg (mul_pos d.shear hx.1).le hy)]
  exact (mul_lt_mul_of_pos_left hx.2.2 (mul_pos d.shear hx.1)).le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le d.shear.le) (by norm_num))

/-- This choice is made once from the drive and the initial fluid.
In particular it is independent of pressure jump, position and label. -/
def weight := (supports d.stiffness f (maxAngle d)).choose

theorem weight_spec : 0 < weight d f ∧
    ∃ m : ℝ, 0 < m ∧ Supports (weight d f) m d.k f (maxAngle d) := by
  obtain ⟨m,hw,hm,hs⟩ := (supports d.stiffness f (maxAngle d)).choose_spec
  exact ⟨hw,m,hm,hs⟩

theorem full_traces {x : X} (hx : x ∈ domain d) (hy : 0 ≤ x 2) {δ : ℝ} (hd : 0 < δ) :
    RankStrong (weight d f) f d.k 1 (angle d x) f.ρ ∧
    RankStrong (weight d f) (f.post δ hd.le) d.k (f.r δ)⁻¹ (angle d x) f.ρ := by
  obtain ⟨m,hm,hs⟩ := (weight_spec d f).2
  exact both_traces hm hs le_rfl (angle_bound d hx hy) hd

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.supports
#print axioms Kasumi.Impact.Atlas.Rail.Armour.both_traces
#print axioms Kasumi.Impact.Atlas.Rail.Armour.angle_bound
#print axioms Kasumi.Impact.Atlas.Rail.Armour.weight_spec
#print axioms Kasumi.Impact.Atlas.Rail.Armour.full_traces
