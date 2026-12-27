import InteractionBlindEliminate
import InteractionDiameters

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}


variable (G : Blind) (s : Instant a) {N : ℕ} {v w : Channels}

def blindSet (N : ℕ) := imagePairs s N ∩ {v | spanCompatible G v}

theorem pair_nonnegative (hv : v ∈ imagePairs s N) : 0 ≤ v.1 ∧ 0 ≤ v.2 := by
  obtain ⟨h₁,h₂⟩ := (image_order s hv).1
  suffices 0 ≤ (lowPair a N s).1 ∧ 0 ≤ (lowPair a N s).2 from
    ⟨this.1.trans h₁,this.2.trans h₂⟩
  have hp : 0 < a.lo+3 := by linarith only [a.strong]
  have hq : 0 < a.lo-1 := sub_pos.mpr a.strong
  have h : partner a.lo = 4*(a.lo-1)/(a.lo+3) := by
    unfold partner rate
    field_simp
    ring
  simp only [lowPair,homogeneous,h,rate]
  have hh := Buried.lag_pos a s.property.1
  constructor <;> positivity

theorem blind_equiv (hv : v ∈ imagePairs s N) :
    v ∈ blindSet G s N ↔ compatibleGain G v := by
  obtain ⟨h₁,h₂⟩ := pair_nonnegative s hv
  exact (and_iff_right hv).trans (gain_elimination G h₁ h₂).symm

theorem blind_compact (N : ℕ) : IsCompact (blindSet G s N) := by
  have h (c : ℝ) : Continuous (fun v => cut G c (together v)) := by
    unfold cut together
    fun_prop
  have hf : Continuous contrast := by unfold contrast; fun_prop
  apply (compact_image s N).inter_right
  exact (isClosed_Icc.preimage total_continuous).inter
    ((isClosed_le (h _) hf).inter (isClosed_le (h _) hf.neg))

theorem raw_window {u c d : ℝ} (hu : u ∈ Icc G.low G.high) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : |u*c-d| ≤ u*G.e) :
    d ∈ Icc ((c-G.e)*G.low) ((c+G.e)*G.high) := by
  obtain ⟨ha,hb⟩ := abs_le.mp he
  constructor
  · rcases le_total (c-G.e) 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h G.pos.le).trans hd
    exact (mul_le_mul_of_nonneg_left hu.1 h).trans (by linarith only [hb])
  exact le_trans (by linarith only [ha] : d ≤ (c+G.e)*u)
    (mul_le_mul_of_nonneg_left hu.2 (add_nonneg hc G.noise))

theorem blind_windows (hv : v ∈ blindSet G s N) :
    v.1 ∈ Icc ((G.c.1-G.e)*G.low) ((G.c.1+G.e)*G.high) ∧
    v.2 ∈ Icc ((G.c.2-G.e)*G.low) ((G.c.2+G.e)*G.high) := by
  obtain ⟨u,hu,he⟩ := (blind_equiv G s hv.1).mp hv
  obtain ⟨h₁,h₂⟩ := pair_nonnegative s hv.1
  exact ⟨raw_window G hu G.first h₁ ((le_add_of_nonneg_right (abs_nonneg _)).trans he),
    raw_window G hu G.second h₂ ((le_add_of_nonneg_left (abs_nonneg _)).trans he)⟩

theorem axis_limits (hv : v ∈ blindSet G s N) (hw : w ∈ blindSet G s N) :
    w.1-v.1 ≤ maxD G-minD G ∧ w.2-v.2 ≤ maxD G-minD G := by
  obtain ⟨⟨hl,_⟩,⟨hm,_⟩⟩ := blind_windows G s hv
  obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := blind_windows G s hw
  unfold minD maxD together
  constructor
  · linarith only [hl,h₁,mul_nonneg G.second (sub_nonneg.mpr G.ordered)]
  linarith only [hm,h₂,mul_nonneg G.first (sub_nonneg.mpr G.ordered)]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.pair_nonnegative
#print axioms Kasumi.Interaction.blind_equiv
#print axioms Kasumi.Interaction.blind_compact
#print axioms Kasumi.Interaction.raw_window
#print axioms Kasumi.Interaction.blind_windows
#print axioms Kasumi.Interaction.axis_limits
