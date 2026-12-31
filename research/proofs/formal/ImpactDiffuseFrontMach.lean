import ImpactDiffuseFrontLax

/-!
Mach calibration and characteristic ordering for every common material law giving the same
germs. The front-relative incident Mach number can be any number above one. Laboratory Mach
can be set independently, including zero.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Interface (Caloric)
open Interface.Germ (Agrees)
open Calorimetry (law)

variable (D : Regime) {u : Caloric} (s : ℝ) (a b : Vec) (c : ℝ)

theorem leading_polarization (hg : Agrees (caloric D) u (columnX D true 0) s)
    (hw : planeKernel D u (columnX D true) (velocity D true) s (leading D true) a b c) :
    c = 0 ∧ (∀ i, i ≠ 0 → a i = 0) ∧
    ∀ i, b i = Real.sqrt (normalStiffness D (columnX D true)) * a i := by
  obtain ⟨ha,hb,hc⟩ := (kernel_iff D _ _ _ _ _ _ _ (stretch_pos D true) hg).mp hw
  rw [leading_rate] at ha hb hc
  have hp := normal_positive D (columnX D true) (stretch_pos D true)
  refine ⟨(mul_eq_zero.mp hc).resolve_left (Real.sqrt_pos.mpr hp).ne',fun i hi => ?_,ha⟩
  have he := hb i
  rw [ha,← mul_assoc,← sq,Real.sq_sqrt hp.le,acoustic,if_neg hi] at he
  exact (mul_eq_zero.mp (show (D.k - normalStiffness D (columnX D true))*a i = 0 by
    rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr
      (transverse_lower D (columnX D true) (stretch_pos D true)).ne)

def wave (D : Regime) (u : Caloric) (j : Bool) (x : X) :=
  characteristic D u (columnX D j) (velocity D j) (ent D j (x 2))

def FirstShock (D : Regime) (u : Caloric) :=
  speedRatio D false = D.mach ∧ 1 < speedRatio D false ∧ speedRatio D true < 1 ∧
  leading D true < D.speed ∧
  ∀ x, (∀ S, wave D u false x S → D.speed < S) ∧ wave D u true x (leading D true) ∧
    (∀ S, wave D u true x S → S = leading D true ∨ D.speed < S) ∧
    ∀ a b c, planeKernel D u (columnX D true) (velocity D true) (ent D true (x 2))
        (leading D true) a b c →
      c = 0 ∧ (∀ i, i ≠ 0 → a i = 0) ∧
        ∀ i, b i = Real.sqrt (normalStiffness D (columnX D true)) * a i

theorem first_shock {G : Plane → ℝ} (hg : law (experiment D) G) :
    FirstShock D (alternative hg) :=
  ⟨mach_identity D,D.compressive.trans_eq (mach_identity D).symm,subsonic D,behind D,
    fun x => ⟨fun S => upstream_order D _ S (material_germ D false x hg),
      leading_mode D true _ (material_germ D true x hg),
      fun S => downstream_order D _ S (material_germ D true x hg),
      fun a b c => leading_polarization D _ a b c (material_germ D true x hg)⟩⟩

def laboratory := |velocity D false 0| / acousticSpeed D false

def setup (w : Medium) (M L : ℝ) (h : 1 < M) : Regime := ⟨w,M,3*w.c*(L-M),h⟩

theorem fixed_material (E : Regime) (h : D.toMedium = E.toMedium) :
    elasticLaw D = elasticLaw E ∧ energy D = energy E := by
  cases D
  cases E
  cases h
  exact ⟨rfl,rfl⟩

theorem calibration (w : Medium) (M L : ℝ) (h : 1 < M) (hl : 0 ≤ L) :
    speedRatio (setup w M L h) false = M ∧ laboratory (setup w M L h) = L := by
  refine ⟨mach_identity _,?_⟩
  rw [laboratory,incident_speed]
  have hr := trace_relative (setup w M L h) false
  rw [Regime.mass] at hr
  change velocity _ false 0 - 3*w.c*(L-M) = 3*w.c*M*1 at hr
  rw [show velocity (setup w M L h) false 0 = 3*w.c*L by linarith only [hr]]
  have hc : 0 < 3*w.c := mul_pos (by norm_num) w.c_pos
  rw [abs_of_nonneg (mul_nonneg hc.le hl)]
  exact mul_div_cancel_left₀ _ hc.ne'

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.leading_polarization
#print axioms Kasumi.Impact.Atlas.DiffuseFront.first_shock
#print axioms Kasumi.Impact.Atlas.DiffuseFront.fixed_material
#print axioms Kasumi.Impact.Atlas.DiffuseFront.calibration
