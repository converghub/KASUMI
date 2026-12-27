import InteractionBlindRange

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

open MeasureTheory
variable (G : Blind) (s : Instant a) (P : FlowData) (ξ z : ℝ) (Φ : Advance)
variable {H : List ℝ} {N : ℕ} {ε η K : ℝ} (T : Buried.Train a)
    (hs : Schedule a 0 H) (ha : P.α≠0) (hp : Fan.positive (resultT a P.α Φ H))
    (hn : T.points.length=N) (he : 0 ≤ ε) (hh : 0 ≤ η) (hb : ε+η=G.e)
open BuriedFV (Components Within closeSum)
variable (h : (blindSet G s N).Nonempty)

def blindJoint (H : List ℝ) (N : ℕ) (ε η K : ℝ) (Y : Components) :=
  ∀ U : Buried.Train a, U.points.length=N → couldRead G s P ξ U ε η →
    Within K (weakComponents P U ξ z Φ H) Y
def blindScalar (H : List ℝ) (N : ℕ) (ε η K y : ℝ) :=
  ∀ U : Buried.Train a, U.points.length=N → couldRead G s P ξ U ε η →
    |observedError P Φ U ξ z H - y| ≤ K

include hs ha hp he hh hb h
theorem blind_joint_minimax :
    (∃ Y, blindJoint G s P ξ z Φ H N ε η K Y) ↔ blindRadius G s H N ≤ K := by
  constructor
  · rintro ⟨Y,hY⟩
    obtain ⟨U,hU,h₁,h₂,_⟩ := blind_high G s P ξ z Φ hs ha hp he hh hb h
    obtain ⟨V,hV,h₃,h₄,_⟩ := blind_low G s P ξ z Φ hs ha hp he hh hb h
    have hl := (abs_le.mp (hY U hU h₁).space).2
    have hu := (abs_le.mp (hY V hV h₃).space).1
    linarith only [hl,hu,h₂,h₄]
  intro hk
  exact ⟨blindEstimate G s P Φ H N,fun U hU hv =>
    looser (blind_certificate G s P ξ z Φ U hs ha hp hU he hh hb hv).all hk⟩

theorem blind_scalar (y : ℝ) :
    blindScalar G s P ξ z Φ H N ε η K y ↔
      |numerical (blindEstimate G s P Φ H N) - y| + blindRadius G s H N ≤ K := by
  constructor
  · intro hy
    obtain ⟨U,hU,h₁,_,h₂⟩ := blind_high G s P ξ z Φ hs ha hp he hh hb h
    obtain ⟨V,hV,h₃,_,h₄⟩ := blind_low G s P ξ z Φ hs ha hp he hh hb h
    have hl := (abs_le.mp (hy U hU h₁)).2
    have hu := (abs_le.mp (hy V hV h₃)).1
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [hl,hu,h₂,h₄]
  intro hk U hU h₁
  have hb := (blind_certificate G s P ξ z Φ U hs ha hp hU he hh hb h₁).signed
  exact (abs_sub_le _ (numerical (blindEstimate G s P Φ H N)) _).trans
    ((add_le_add_right hb _).trans ((add_comm _ _).trans_le hk))

theorem blind_scalar_minimax :
    (∃ y, blindScalar G s P ξ z Φ H N ε η K y) ↔ blindRadius G s H N ≤ K := by
  simp only [blind_scalar G s P ξ z Φ hs ha hp he hh hb h]
  constructor
  · rintro ⟨y,hy⟩
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hy
  intro hk
  exact ⟨numerical (blindEstimate G s P Φ H N),by rwa [sub_self,abs_zero,zero_add]⟩



theorem full_blind_minimax :
    (∃ Y : Components, ∀ T : Buried.Train a, T.points.length=N → couldRead G s P ξ T ε η →
      Certificate P ξ z Φ T H Y K) ↔ blindRadius G s H N ≤ K := by
  constructor
  · rintro ⟨Y,hY⟩
    exact (blind_joint_minimax G s P ξ z Φ hs ha hp he hh hb h).mp
      ⟨Y,fun T hT hv => (hY T hT hv).all⟩
  intro hk
  refine ⟨blindEstimate G s P Φ H N,?_⟩
  intro T hT hv
  have hh' := blind_certificate G s P ξ z Φ T hs ha hp hT he hh hb hv
  exact ⟨looser hh'.all hk,hh'.closed,hh'.time,hh'.iterate,hh'.signed.trans hk,
    absolute_bounds (hh'.signed.trans hk)⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.blind_joint_minimax
#print axioms Kasumi.Interaction.blind_scalar
#print axioms Kasumi.Interaction.blind_scalar_minimax
#print axioms Kasumi.Interaction.full_blind_minimax
