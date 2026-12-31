import ImpactCylinderRimInteger
import ImpactCylinderRimValidity
import ImpactCylinderRimClassification

/-! Entry point for the translating capillary arc.

The frame statements for weak mechanical rows apply to general finite
spatial graph atlases. The exact flow and thermometry theorems use the
specific sliding, reinforced, two-stream Rim family. The reported Mach
number is the incoming gas sample in the lab. The relative normal Mach
is independently supersonic. The moving band follows the wave. Thermal
readings are caloric net fluxes less reversible work. The comparison
solver advances only the matched drag mode. Its spatial term includes
model reduction. No result here assumes that a general initial-value
problem reduces to this explicit family. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


variable {r c} {T : ℝ}

theorem moving_experiment (h : InteriorRun r c T) :
    Motion r f c v ∧ positivePressure (flight r f c v) ∧
    ((∃ z φ, |z| < c.R/2 ∧ Detection r f c v T z φ) ↔ active v) ∧
    ((∃ a b, Band c a b ∧ flux r f c v T a b .energy ≠ 0) ↔ active v) ∧
    ∀ p a b, 0 < p → Band c a b → Experiment r f c v p T a b := by
  have ht := h.duration.le.trans (min_le_left _ _)
  have hs := ((Rail.critical_slip_nonpos r).mpr h.order).trans r.d.slip.le
  exact ⟨admissible_motion f v h,(pressure_iff _ _ _ _).mpr h.pressure,
    detection_iff r f c v h.start ht hs,active_flux r f c v h.start ht,
    fun _ _ _ hp hb => band_experiment f v hp h hb⟩

variable {M N γ ρ ε : ℝ}

theorem all_mach_experiment (c : Arc) (d : Rail.Drive) (g : StiffPhase.EOS)
    (hρ : 0 < ρ) (hγ : 1 < γ) (hg : Rim.gap c < 1/γ) (hM : 0 < M) (hN : 1 < N)
    (y z ω : ℝ) (hv : y ≠ 0 ∨ z ≠ 0) (S : Finset ℝ) (hε : 0 < ε) :
    let R := Rail.build d ⟨γ,N,hγ,hN⟩ 0 g hρ
    ∃ (u : ℝ) (w : Vec) (p : Profile), 0 < u ∧ w 1 = y ∧ w 2 = z ∧
      (∀ x ∈ insert (-1/2) S, p.u x = u) ∧ (∀ x, |p.u x - u| < ε) ∧
      (∀ i t Z, readings R p c w i t Z M N ω) ∧
      Motion R p c w ∧ positivePressure (flight R p c w) ∧
      ∀ T ∈ Ioo (0:ℝ) (Rail.horizon R),
        (∃ Z φ, |Z| < c.R/2 ∧ Detection R p c w T Z φ) ∧
        (∃ a b, Band c a b ∧ flux R p c w T a b .energy ≠ 0) ∧
        ∀ P a b, 0 < P → Band c a b → Experiment R p c w P T a b := by
  intro R
  obtain ⟨u,w,p,hu,hy,hz,hs,hp,he,hm,_⟩ :=
    (all_mach c d g hρ hγ hM.le hN y z ω S hε).mpr (fun h => False.elim (hM.ne' h))
  have ha : active w := by rw [active,hy,hz]; exact hv
  refine ⟨u,w,p,hu,hy,hz,hs,hp,he,hm,hm.pressure.mpr hg,?_⟩
  intro T hT
  have hr : InteriorRun R c T := ⟨rfl,hT.1,hT.2,le_rfl,hg⟩
  obtain ⟨_,_,hd,hb,hx⟩ := moving_experiment p w hr
  exact ⟨hd.mpr ha,hb.mpr ha,hx⟩


/-- For any radius, the indicated positive tension leaves half the
upstream pressure in reserve. The full band sees strictly positive net
capillary work. The half-width increment three gives a fourfold cap. -/
theorem fourfold_mach (d : Rail.Drive) (g : StiffPhase.EOS)
    (hρ : 0 < ρ) (hγ : 1 < γ) (hM : 0 < M) (hN : 1 < N) (ω : ℝ)
    {A : ℝ} (hA : 0 < A) :
    let r := Rail.build d ⟨γ,N,hγ,hN⟩ 0 g hρ
    ∃ (c : Arc) (w : Vec) (f : Profile),
      c.R = A ∧ c.σ = A*(1/γ/2) ∧ w 1 = M ∧ w 2 = 0 ∧
      (∀ i t Z, readings r f c w i t Z M N ω) ∧
      Motion r f c w ∧ positivePressure (flight r f c w) ∧
      ∀ T ∈ Ioo (0:ℝ) (Rail.horizon r),
        (∃ φ, Detection r f c w T 0 φ) ∧
        flux r f c w T (-(A/2)) (A/2) .energy = 4*T*c.σ*M ∧ 0 < 4*T*c.σ*M ∧
        Fourfold r f c w T (-(A/2)) (A/2) ∧ Experiment r f c w 3 T (-(A/2)) (A/2) := by
  intro r
  have hγ' := zero_lt_one.trans hγ
  let c : Arc := ⟨A,A*(1/γ/2),hA,by positivity⟩
  have hg : Rim.gap c < 1/γ := by
    change A*(1/γ/2)/A < 1/γ
    rw [mul_div_cancel_left₀ _ hA.ne']
    exact half_lt_self (by positivity)
  obtain ⟨_,w,f,_,hy,hz,_,_,he,hm,hp,_⟩ :=
    all_mach_experiment c d g hρ hγ hg hM hN M 0 ω (.inl hM.ne') ∅ one_pos
  refine ⟨c,w,f,rfl,rfl,hy,hz,he,hm,hp,?_⟩
  intro T hT
  have hr : InteriorRun r c T := ⟨rfl,hT.1,hT.2,le_rfl,hg⟩
  have ht := hr.duration.le.trans (min_le_left _ _)
  have hs := ((Rail.critical_slip_nonpos r).mpr hr.order).trans r.d.slip.le
  have h₀ : |(0:ℝ)| < c.R/2 := by rw [abs_zero]; exact half_pos c.radius
  have ha : powerDensity c w 0 ≠ 0 := by
    rw [powerDensity,hy,zero_div,zero_mul,sub_zero]
    exact (mul_pos (Rim.gap_pos c) hM).ne'
  have hh := (full_transfer f w c hT.1 ht).2.2.2.2
  rw [hy] at hh
  exact ⟨detect_at r f c w hT.1 ht hs h₀ ha,hh,
    mul_pos (mul_pos (mul_pos (by norm_num) hT.1) c.tension) hM,
    fourfold_budget f w hr (wide c),band_experiment f w (by norm_num) hr (wide c)⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_experiment
#print axioms Kasumi.Impact.Atlas.Cylinder.all_mach_experiment
#print axioms Kasumi.Impact.Atlas.Cylinder.fourfold_mach
