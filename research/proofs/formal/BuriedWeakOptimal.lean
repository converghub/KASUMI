import BuriedWeakFeasible

/-! Conditional minimax radius for the sum of the two absolute errors. Competitors are arbitrary reported pairs and need not lie on the constitutive curve. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable (a : Range) (L : I → ℝ) (i : I) (s ε : ℝ)

def jointError (H W p : ℝ) :=
  |H-irreversible i p| + |W-reversible L i p|

def centralPressure := fromSignal L i (midData a L i s ε)
def centralHeat := irreversible i (centralPressure a L i s ε)
def centralWork := reversible L i (centralPressure a L i s ε)

theorem estimate_miss (H W p : ℝ) :
    |H+W-output L i p| ≤ jointError L i H W p := by
  rw [show H+W-output L i p = (H-irreversible i p)+(W-reversible L i p) by
    unfold output reversible
    ring]
  exact abs_add_le _ _

theorem centered_error {p : ℝ} (hf : feasible a L i s ε p) :
    jointError L i (centralHeat a L i s ε) (centralWork a L i s ε) p =
      |midData a L i s ε-output L i p| := by
  have hp := (feasible_char a L i s ε p).mp hf
  have hm : midData a L i s ε ∈ Icc (lowData a L i s ε) (highData a L i s ε) := by
    unfold midData
    constructor <;> linarith only [hp.1,hp.2]
  have hq := (feasible_decode a L i s ε hm).1
  unfold jointError centralHeat centralWork centralPressure
  rw [exact_distance hf.1 hq,output_left]

theorem center_guarantee {p : ℝ} (hf : feasible a L i s ε p) :
    jointError L i (centralHeat a L i s ε) (centralWork a L i s ε) p ≤
      jointRadius a L i s ε := by
  have hp := (feasible_char a L i s ε p).mp hf
  rw [centered_error a L i s ε hf,abs_le]
  unfold midData jointRadius
  constructor <;> linarith only [hp.1,hp.2]

theorem attain_lower (hc : compatible a L i s ε) (H W : ℝ) :
    ∃ p, feasible a L i s ε p ∧
      jointRadius a L i s ε + |H+W-midData a L i s ε| ≤ jointError L i H W p := by
  rcases le_total (midData a L i s ε) (H+W) with h|h
  · refine ⟨_,feasible_decode a L i s ε (left_mem_Icc.mpr hc),?_⟩
    refine le_trans ?_ (estimate_miss L i H W _)
    rw [output_left,abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_trans _ (le_abs_self _)
    unfold jointRadius midData
    linarith
  refine ⟨_,feasible_decode a L i s ε (right_mem_Icc.mpr hc),?_⟩
  refine le_trans ?_ (estimate_miss L i H W _)
  rw [output_left,abs_of_nonpos (sub_nonpos.mpr h)]
  apply le_trans _ (neg_le_abs _)
  unfold jointRadius midData
  linarith

theorem optimal (hc : compatible a L i s ε) :
    IsLeast {R : ℝ | ∃ H W, ∀ p, feasible a L i s ε p → jointError L i H W p ≤ R}
      (jointRadius a L i s ε) := by
  refine ⟨⟨_,_,fun _ hp => center_guarantee a L i s ε hp⟩,?_⟩
  rintro R ⟨H,W,h⟩
  obtain ⟨p,hp,hb⟩ := attain_lower a L i s ε hc H W
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hb.trans (h p hp))

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.estimate_miss
#print axioms Kasumi.BuriedWeak.centered_error
#print axioms Kasumi.BuriedWeak.center_guarantee
#print axioms Kasumi.BuriedWeak.attain_lower
#print axioms Kasumi.BuriedWeak.optimal
