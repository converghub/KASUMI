import ImpactRimEntropyFront

/-! The distributional divergence of the physical entropy flux is a
volume integral plus the exposed jumps. This identity holds without a
slip speed bound. The bound suffices for a positive distribution. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i : Bool) {φ : Scalar}

def entropyFlux := readout (mesh r f c) (entropyCurrent r c i)

def EntropyInequality : Prop :=
  ∀ φ, Test φ → 0 ≤ φ → tsupport φ ⊆ domain r c →
    (∫ x, Wedge.work φ (entropyFlux r f c i) x) ≤ 0

def SecondLaw : Prop := ∀ n, EntropyInequality r f c n

theorem entropy_integrable (hp : Test φ) (hs : tsupport φ ⊆ domain r c) :
    Integrable (Wedge.work φ (entropyFlux r f c i)) volume := by
  rw [entropyFlux,←continued_work r f c i hs]
  exact work_integrable (global_weak (entropy_smooth i r f c)).coeff hp

theorem entropy_components (hp : Nice φ) (hk : HasCompactSupport φ)
    (hs : Function.support φ ⊆ domain r c) :
    account (density (continuedCurrent r c i)) (jump (continuedCurrent r c i)) (mesh r f c) φ =
      Flow.component (mesh r f c) (volumeEntropy i) φ +
      surface (mesh r f c) (jump (entropyCurrent r c i)) φ := by
  rw [decompose (density_nice (entropy_smooth i r f c)) _ hp hk,
    agree_surface (continued_data r f c i).2 hs]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change density (continuedCurrent r c i) (select (mesh r f c) x) x * φ x =
    volumeEntropy i (select (mesh r f c) x) x * φ x
  by_cases hx : x ∈ domain r c
  · rw [continued_density r c i _ _ hx.1.2.2]
    exact congrArg (· * φ x) (every_select (entropy_density r f c i x hx.1.2.2) x)
  simp only [if_outside hs hx,mul_zero]

theorem entropy_balance (hp : Test φ) (hs : tsupport φ ⊆ domain r c) :
    (∫ x, Wedge.work φ (entropyFlux r f c i) x) +
      (Flow.component (mesh r f c) (volumeEntropy i) φ +
        surface (mesh r f c) (jump (entropyCurrent r c i)) φ) = 0 := by
  rw [entropyFlux,←continued_work r f c i hs,
    ←entropy_components r f c i (nice hp.smooth.continuous) hp.cpt ((subset_tsupport φ).trans hs)]
  exact (global_weak (entropy_smooth i r f c)).equation φ hp

theorem entropy_nonneg (hc : Rail.criticalSlip r ≤ r.d.V)
    (hs : Function.support φ ⊆ domain r c) (hn : 0 ≤ φ) :
    0 ≤ Flow.component (mesh r f c) (volumeEntropy i) φ ∧
    0 ≤ surface (mesh r f c) (jump (entropyCurrent r c i)) φ :=
  ⟨entropy_volume_nonneg r f c i hs hn,surface_pos (entropy_edges r f c i hc) hs hn⟩

theorem second_law (hc : Rail.criticalSlip r ≤ r.d.V) : SecondLaw r f c := by
  intro n φ hp hn hs
  obtain ⟨hv,hj⟩ := entropy_nonneg r f c n hc ((subset_tsupport φ).trans hs) hn
  exact (le_add_of_nonneg_right (add_nonneg hv hj)).trans_eq (entropy_balance r f c n hp hs)

theorem perfect_second_law (h : Rail.PerfectSlip r) : SecondLaw r f c := by
  apply second_law
  apply le_trans _ r.d.slip.le
  rw [Rail.critical_slip_nonpos,(Rail.perfect_slip_iff r).mp h]

theorem build_second_law (d : Rail.Drive) (p : Crossing.Params) (D : ℝ)
    (g : StiffPhase.EOS) {ρ : ℝ} (hρ : 0 < ρ) :
    SecondLaw (Rail.build d p D g hρ) f c :=
  perfect_second_law _ f c (Rail.build_perfect_slip d g p D hρ)

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.entropy_integrable
#print axioms Kasumi.Impact.Atlas.Rim.entropy_components
#print axioms Kasumi.Impact.Atlas.Rim.entropy_balance
#print axioms Kasumi.Impact.Atlas.Rim.entropy_nonneg
#print axioms Kasumi.Impact.Atlas.Rim.second_law
#print axioms Kasumi.Impact.Atlas.Rim.perfect_second_law
#print axioms Kasumi.Impact.Atlas.Rim.build_second_law
