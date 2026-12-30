import ImpactFiberThermal
import ImpactRailState

/-! A simultaneous time interval for both streams and both shock traces.
The lower bound on compression is uniform over all positive finite
pressure jumps. The thermal modulus is smallest before compression.
These claims concern the reinforced solid, with the label fixed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled CrystalStability

def minStretch (f : Fluid) := (f.g.γ - 1) / (f.g.γ + 1)

def solidTime (d : Drive) (f : Fluid) :=
  min (d.ν / d.k) (min (minStretch f ^ 2 / (10*d.α))
    (f.P * f.ρ⁻¹ / (10*d.k*d.α)))

/-- The current body determines both the stored energy and the base
deformation. The reference mass density is supplied independently, so
the two traces can be tested with a common reference density. -/
def solidLine (d : Drive) (f : Fluid) (u J ρ₀ : ℝ) (x : X) (hy : x 2 < 2)
    (i : Bool) (a b : Vec) (c t : ℝ) :=
  let B := body d f u J true i
  let F := variation (B.F x) a b t
  B.W F + (thermalEOS f.g (factor_pos i x hy)).U (jac F / ρ₀) (entropy f (factor i x) + t*c)

def SolidStrong (d : Drive) (f : Fluid) (u J ρ₀ : ℝ) (x : X) (hy : x 2 < 2) : Prop :=
  ∀ (i : Bool) (a b : Vec) (c : ℝ), (a ≠ 0 ∧ b ≠ 0) ∨ c ≠ 0 →
    0 < deriv (deriv (solidLine d f u J ρ₀ x hy i a b c)) 0

variable (d : Drive) (f : Fluid)

theorem stretch_range : 0 < minStretch f ∧ minStretch f < 1 := by
  have hg := f.g.exponent
  have hp : 0 < f.g.γ + 1 := by linarith
  exact ⟨div_pos (sub_pos.mpr hg) hp,(div_lt_one hp).mpr (by linarith)⟩

theorem solid_time_pos : 0 < solidTime d f := by
  have ha := d.shear
  have hk := d.stiffness
  have hp := f.P_pos
  have hr := f.density
  have hj := (stretch_range f).1
  have hv := d.viscosity
  unfold solidTime
  positivity

theorem stretch_compressed {δ : ℝ} (hd : 0 < δ) :
    minStretch f < (f.r δ)⁻¹ ∧ (f.r δ)⁻¹ < 1 := by
  have hk := f.K_pos hd.le
  have hg : 0 < f.g.γ + 1 := by linarith only [f.g.exponent]
  rw [Fluid.r,inv_div]
  constructor
  · rw [minStretch,div_lt_div_iff₀ hg hk]
    unfold Fluid.K Fluid.B
    linarith only [f.A_pos]
  exact (div_lt_one hk).mpr (sub_lt_self _ hd)

theorem modulus_compressed {δ : ℝ} (hd : 0 < δ) :
    f.P * f.ρ⁻¹ < volumeModulus (f.post δ hd.le) (f.r δ)⁻¹ := by
  have h : volumeModulus (f.post δ hd.le) (f.r δ)⁻¹ = (f.P + δ) * f.ρ⁻¹ * f.r δ := by
    rw [volumeModulus,f.post_P hd.le,show (f.post δ hd.le).ρ = f.ρ * f.r δ from rfl]
    rw [mul_inv_rev,inv_pow,div_inv_eq_mul]
    have hr := f.r_pos hd.le
    rw [sq]
    calc
      _ = (f.P+δ)*f.ρ⁻¹ * f.r δ * ((f.r δ)⁻¹ * f.r δ) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hr.ne',mul_one]
  rw [h]
  have hr := inv_pos.mpr f.density
  exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right f.P hd) hr).trans
    (lt_mul_of_one_lt_right (mul_pos (add_pos f.P_pos hd) hr) (f.r_gt hd))

theorem solid_bounds {x : X} (ht : 0 < x 0) (hT : x 0 < solidTime d f)
    (hy : 0 ≤ x 2) (hz : x 2 < 2) :
    x ∈ domain d ∧ 5 * |angle d x| < minStretch f ^ 2 ∧
    5*d.k*|angle d x| < f.P * f.ρ⁻¹ := by
  obtain ⟨hv,hg,hm⟩ := (show x 0 < d.ν / d.k ∧ x 0 < minStretch f ^ 2 / (10*d.α) ∧
      x 0 < f.P * f.ρ⁻¹ / (10*d.k*d.α) by simpa only [solidTime,lt_min_iff] using hT)
  have ha := d.shear
  have hk := d.stiffness
  have hax := mul_pos ha ht
  have hθ : |angle d x| < d.α * x 0 * 2 := by
    rw [angle,abs_of_nonneg (mul_nonneg hax.le hy)]
    exact mul_lt_mul_of_pos_left hz hax
  refine ⟨⟨ht,?_,hz⟩,?_,?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ hk).mp hv
  · linarith only [hθ,(lt_div_iff₀ (by positivity : 0 < 10*d.α)).mp hg]
  · linarith only [mul_lt_mul_of_pos_left hθ hk,(lt_div_iff₀ (by positivity : 0 < 10*d.k*d.α)).mp hm]

theorem solid_strong {J ρ₀ : ℝ} (hJ : 0 < J) (hu : J ≤ 1) (hρ : f.ρ * J = ρ₀)
    {x : X} (hy : x 2 < 2) (hg : 5 * |angle d x| < J^2)
    (hv : 5*d.k*|angle d x| < volumeModulus f J) (u : ℝ) :
    SolidStrong d f u J ρ₀ x hy := by
  subst ρ₀
  intro i a b c hne
  exact rank_strong f (factor_pos i x hy) d.stiffness hJ hu hg hv hne

theorem both_traces {x : X} (ht : 0 < x 0) (hT : x 0 < solidTime d f)
    (hy : 0 ≤ x 2) (hz : x 2 < 2) {δ : ℝ} (hd : 0 < δ) (u v : ℝ) :
    x ∈ domain d ∧ SolidStrong d f u 1 f.ρ x hz ∧
    SolidStrong d (f.post δ hd.le) v (f.r δ)⁻¹ f.ρ x hz := by
  obtain ⟨hx,hg,hm⟩ := solid_bounds d f ht hT hy hz
  obtain ⟨hp,hl⟩ := stretch_range f
  obtain ⟨hj,hu⟩ := stretch_compressed f hd
  refine ⟨hx,solid_strong d f zero_lt_one le_rfl (mul_one _) hz
    (hg.trans (sq_lt_sq' (by linarith only [hp]) hl)) ?_ u,
    solid_strong d (f.post δ hd.le) (hp.trans hj) hu.le ?_ hz
      (hg.trans (sq_lt_sq' (by linarith only [hp,hj]) hj)) (hm.trans (modulus_compressed f hd)) v⟩
  · simpa [volumeModulus] using hm
  change f.ρ * f.r δ * (f.r δ)⁻¹ = f.ρ
  rw [mul_assoc,mul_inv_cancel₀ (f.r_pos hd.le).ne',mul_one]

/-- A single upper bound on the drive keeps the whole open interval
of positive solid viscosity within the proven ellipticity region. -/
def shearLimit := min (d.k * minStretch f ^ 2) (f.P * f.ρ⁻¹) / (10*d.ν)

theorem shear_limit_pos : 0 < shearLimit d f := by
  have hp := f.P_pos
  have hr := f.density
  have hj := (stretch_range f).1
  have hk := d.stiffness
  have hn := d.viscosity
  unfold shearLimit
  positivity

theorem solid_full_time (hd : d.α ≤ shearLimit d f) : solidTime d f = d.ν/d.k := by
  have ha := d.shear
  have hk := d.stiffness
  have hn := d.viscosity
  obtain ⟨hj,hp⟩ := le_min_iff.mp ((le_div_iff₀ (by positivity : 0 < 10*d.ν)).mp hd)
  apply min_eq_left
  apply le_min
  · rw [div_le_div_iff₀ hk (by positivity : 0 < 10*d.α)]
    linarith only [hj]
  rw [div_le_div_iff₀ hk (by positivity : 0 < 10*d.k*d.α)]
  linarith only [mul_le_mul_of_nonneg_right hp hk.le]

def limitedDrive : Drive :=
  { d with α := min d.α (shearLimit d f), shear := lt_min d.shear (shear_limit_pos d f) }

theorem full_traces {x : X} (hx : x ∈ domain d) (hy : 0 ≤ x 2)
    {δ : ℝ} (hd : 0 < δ) (u v : ℝ) :
    SolidStrong (limitedDrive d f) f u 1 f.ρ x hx.2.2 ∧
    SolidStrong (limitedDrive d f) (f.post δ hd.le) v (f.r δ)⁻¹ f.ρ x hx.2.2 := by
  have he : (limitedDrive d f).α ≤ shearLimit (limitedDrive d f) f :=
    min_le_right d.α (shearLimit d f)
  have ht : x 0 < solidTime (limitedDrive d f) f := by
    rw [solid_full_time _ _ he]
    exact (lt_div_iff₀ d.stiffness).mpr ((mul_comm _ _).trans_lt hx.2.1)
  exact (both_traces (limitedDrive d f) f hx.1 ht hy hx.2.2 hd u v).2

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.stretch_range
#print axioms Kasumi.Impact.Atlas.Rail.solid_time_pos
#print axioms Kasumi.Impact.Atlas.Rail.stretch_compressed
#print axioms Kasumi.Impact.Atlas.Rail.modulus_compressed
#print axioms Kasumi.Impact.Atlas.Rail.solid_bounds
#print axioms Kasumi.Impact.Atlas.Rail.solid_strong
#print axioms Kasumi.Impact.Atlas.Rail.both_traces
#print axioms Kasumi.Impact.Atlas.Rail.shear_limit_pos
#print axioms Kasumi.Impact.Atlas.Rail.solid_full_time
#print axioms Kasumi.Impact.Atlas.Rail.full_traces
