import ImpactArmourCompact
import ImpactFiberThermal

/-! The heat capacity label is frozen during each variation but arbitrary
in the conclusion. Its square completes the true thermoelastic Hessian.
The same weight works throughout a stretch and shear rectangle and for
every bulk modulus above a fixed positive lower bound. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled PhaseAffine CrystalStability Filter Topology

def Coercive (w m k K J G : ℝ) : Prop :=
  ∀ a b : Vec, m * (dot a a * dot b b) ≤ form w k K J G a b

theorem uniform {k K j : ℝ} (hk : 0 < k) (hK : 0 < K) (hj : 0 < j) (u M : ℝ) :
    ∃ w m : ℝ, 0 < w ∧ 0 < m ∧ ∀ v ≥ w, ∀ J ∈ Set.Icc j u, ∀ G : ℝ, |G| ≤ M →
      ∀ L ≥ K, Coercive v m k L J G := by
  obtain ⟨w,m,hw,hm,h⟩ := compact_coercive
    ((isCompact_Icc (a:=j) (b:=u)).prod (isCompact_Icc (a:= -M) (b:=M)))
    (continuous_const (y:=k)) (continuous_const (y:=K)) continuous_fst continuous_snd
    (fun _ hx => ⟨hk,hK,hj.trans_le hx.1.1⟩)
  exact ⟨w,m,hw,hm,fun v hv J hJ G hG => h (J,G) ⟨hJ,abs_le.mp hG⟩ v hv⟩

theorem strongly_elliptic {k K J : ℝ} (hk : 0 < k) (hK : 0 < K) (hJ : 0 < J) (G : ℝ) :
    ∃ w : ℝ, 0 < w ∧ ∀ v ≥ w, ∀ U : ℝ → ℝ,
      (∀ᶠ x in 𝓝 J, DifferentiableAt ℝ U x) → HasDerivAt (deriv U) K J →
      ∀ a b : Vec, a ≠ 0 → b ≠ 0 →
        0 < deriv (deriv (fun t =>
          let F := variation (tilt J G) a b t
          energy v k F + U (jac F))) 0 := by
  obtain ⟨w,m,hw,hm,h⟩ := uniform hk hK hJ J |G|
  refine ⟨w,hw,fun v hv U hU hd a b ha hb => ?_⟩
  rw [(total_second hU hd v k G a b).deriv]
  exact (mul_pos hm (mul_pos (norm_sq_positive ha) (norm_sq_positive hb))).trans_le
    (h v hv J ⟨le_rfl,le_rfl⟩ G le_rfl K le_rfl a b)

variable (w : ℝ) (f : Fluid) {h : ℝ} (hh : 0 < h)

def rankLine (k J G ρ₀ : ℝ) (a b : Vec) (c t : ℝ) :=
  let F := variation (tilt J G) a b t
  energy w k F + (thermalEOS f.g hh).U (jac F / ρ₀) (entropy f h + t*c)

def RankStrong (k J G ρ₀ : ℝ) : Prop :=
  ∀ {l : ℝ} (hl : 0 < l) (a b : Vec) (c : ℝ), (a ≠ 0 ∧ b ≠ 0) ∨ c ≠ 0 →
    0 < deriv (deriv (rankLine w f hl k J G ρ₀ a b c)) 0

theorem rank_second (k G : ℝ) {J ρ₀ : ℝ} (hJ : 0 < J) (hρ : f.ρ * J = ρ₀)
    (a b : Vec) (c : ℝ) :
    let L := jacRate (tilt J G) a b
    HasDerivAt (deriv (rankLine w f hh k J G ρ₀ a b c))
      (form w k (volumeModulus f J) J G a b + thermalSquare f h (L/J) c) 0 := by
  let L := jacRate (tilt J G) a b
  have he : rankLine w f hh k J G ρ₀ a b c = fun t =>
      energy w k (variation (tilt J G) a b t) + heatLine f hh (L/J) c t := by
    funext t
    simp only [rankLine,heatLine,volLine,affine_jacobian,tilt_jac,←hρ,L]
    have hv (D : ℝ) : (J + t*D) / (f.ρ*J) = f.ρ⁻¹ + t * (D / J * f.ρ⁻¹) := by
      rw [mul_comm f.ρ,←div_div,add_div,div_self hJ.ne',mul_div_assoc,div_eq_mul_inv _ f.ρ]
      ring
    rw [hv]
  rw [he]
  have hs := (energy_second w k J G a b).add (heat_second f hh (L/J) c)
  have he' : form w k 0 J G a b + (f.P * f.ρ⁻¹ * (L/J)^2 + thermalSquare f h (L/J) c) =
      form w k (volumeModulus f J) J G a b + thermalSquare f h (L/J) c := by
    rw [volumeModulus,div_pow]
    unfold form bare L
    ring
  rw [he'] at hs
  apply hs.congr_of_eventuallyEq
  filter_upwards [vol_near f (L/J)] with t ht
  exact deriv_add (line_deriv (potential w k) (tilt J G) a b t).differentiableAt
    (heat_deriv f hh (L/J) c t ht).differentiableAt

theorem rank_bound {m k J G ρ₀ : ℝ} (hJ : 0 < J) (hρ : f.ρ * J = ρ₀)
    (he : Coercive w m k (volumeModulus f J) J G) (a b : Vec) (c : ℝ) :
    m * (dot a a * dot b b) + thermalSquare f h (jacRate (tilt J G) a b / J) c ≤
      deriv (deriv (rankLine w f hh k J G ρ₀ a b c)) 0 := by
  rw [(rank_second w f hh k G hJ hρ a b c).deriv]
  exact add_le_add (he a b) le_rfl

theorem rank_strong {m k J G ρ₀ : ℝ} (hJ : 0 < J) (hρ : f.ρ * J = ρ₀)
    (hm : 0 < m) (he : Coercive w m k (volumeModulus f J) J G) :
    RankStrong w f k J G ρ₀ := by
  intro l hl a b c hne
  apply lt_of_lt_of_le _ (rank_bound w f hl hJ hρ he a b c)
  have ht := div_pos (mul_pos f.P_pos (inv_pos.mpr f.density)) (sub_pos.mpr f.g.exponent)
  by_cases hab : a ≠ 0 ∧ b ≠ 0
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hm (mul_pos (norm_sq_positive hab.1) (norm_sq_positive hab.2)))
      (mul_nonneg ht.le (sq_nonneg _))
  have hc := hne.resolve_left hab
  have hz : jacRate (tilt J G) a b = 0 := by
    by_cases ha : a = 0
    · simp [ha,volume_rate]
    have hb : b = 0 := by_contra fun hb => hab ⟨ha,hb⟩
    simp [hb,volume_rate]
  have hn (u : Vec) : 0 ≤ dot u u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  apply add_pos_of_nonneg_of_pos (mul_nonneg hm.le (mul_nonneg (hn a) (hn b)))
  rw [thermalSquare,hz,zero_div,mul_zero,sub_zero]
  exact mul_pos ht (sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero hc hl.ne') f.g.capacity.ne'))

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.uniform
#print axioms Kasumi.Impact.Atlas.Rail.Armour.strongly_elliptic
#print axioms Kasumi.Impact.Atlas.Rail.Armour.rank_second
#print axioms Kasumi.Impact.Atlas.Rail.Armour.rank_bound
#print axioms Kasumi.Impact.Atlas.Rail.Armour.rank_strong
