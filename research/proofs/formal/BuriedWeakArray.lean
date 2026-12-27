import BuriedWeakChannels

/-! The threshold persists for any indexed collection of fixed local tests, even an infinite collection. Noise is bounded separately in each coordinate. The target is the mixture shock total on the prescribed two-profile class. -/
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

variable {d x : ℝ} {n : ℕ} (P : Setup) (K : Fits a d n x)
    (ξ : ℝ) (B : Rect) (r t₀ t₁ : ℝ) (i : I) (z : ℝ)

open scoped Classical
variable {β : Type*} (channel : β → Channel a n) (ε : β → ℝ)

def observed (e : Bool) := fun b => channelValue P K ξ e (channel b)

def separates (d : ℝ) := ∃ b, 4*ε b < j (channel b).phase*d

theorem sharp_array (hc : Continuous P.b) (hn : 1 ≤ n) (hy : t ∈ times a) (he : ∀ b, 0 ≤ ε b) :
    IsLeast (arrayRisk (twinHistory P K z) (observed P K ξ channel) (twinHeat P K z t) ε)
      (if separates channel ε d then 0 else 32*t*separated d n x) := by
  split
  · rename_i h
    obtain ⟨b,hb⟩ := h
    apply array_resolved _ _ _ _ he
    refine ⟨b,?_⟩
    unfold observed
    rw [channel_gap P K ξ hc]
    linarith
  rename_i h
  have hu : ∀ b, |observed P K ξ channel true b - observed P K ξ channel false b| ≤ 2*ε b := by
    intro b
    unfold observed
    rw [channel_gap P K ξ hc]
    have hn' : ¬4*ε b < j (channel b).phase*d := fun hb => h ⟨b,hb⟩
    linarith
  have ht : twinHistory P K z false = twinHistory P K z true :=
    same_history P.D P.b z P.α P.L P.hL K hn
  have h₀ := array_aliased _ _ _ _ ht (twin_order P K z hn hy) hu
  rw [twin_gap P K z hn hy,
    show 64*t*separated d n x/2 = 32*t*separated d n x by ring] at h₀
  exact h₀

theorem simultaneous_overlap (hc : Continuous P.b) (h : ¬separates channel ε d) :
    ∃ w : β → ℝ, ∀ e b, |w b - observed P K ξ channel e b| ≤ ε b := by
  let f := observed P K ξ channel
  refine ⟨fun b => (f false b+f true b)/2,?_⟩
  intro e b
  have hf : |f true b-f false b| ≤ 2*ε b := by
    have he : ¬4*ε b < j (channel b).phase*d := fun hb => h ⟨b,hb⟩
    unfold f observed
    rw [channel_gap P K ξ hc]
    linarith
  have hv := abs_le.mp hf
  change |(f false b+f true b)/2-f e b| ≤ ε b
  cases e <;> rw [abs_le] <;> constructor <;> linarith

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.sharp_array
#print axioms Kasumi.BuriedWeak.simultaneous_overlap
