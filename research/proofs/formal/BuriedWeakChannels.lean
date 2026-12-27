import BuriedWeakMultiple

/-! Every tile in the two finite-difference trains differs by exactly the same pressure increment in absolute value. This controls both sides, every phase and all admissible observation windows. -/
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

theorem append_distance {A B C D : List ℝ}
    (h₁ : List.Forall₂ (fun p q => |p-q|=d) A B)
    (h₂ : List.Forall₂ (fun p q => |p-q|=d) C D) :
    List.Forall₂ (fun p q => |p-q|=d) (A++C) (B++D) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem tile_distance (hd : 0 < d) (n : ℕ) (x : ℝ) (e : Bool) :
    List.Forall₂ (fun p q => |p-q|=d) (tiles d n e x) (tiles d n (!e) x) := by
  induction n generalizing x e with
  | zero =>
    cases e <;> simp only [tiles,Bool.not_false,Bool.not_true] <;>
      exact .cons (by simp [abs_of_pos hd]) .nil
  | succ n ih =>
    rw [tiles,tiles]
    exact append_distance (ih x e) (ih (x+d) (!e))

structure Channel (a : Range) (n : ℕ) where
  tile : Fin (2^n)
  phase : I
  side : ℝ
  rect : Rect
  first : ℝ
  last : ℝ
  orientation : side^2=1
  ordered : first < last
  within : Icc first last ⊆ times a
  positive : OpenRect rect

def channelIndex (e : Bool) (c : Channel a n) : Index (train K e) :=
  ⟨c.tile.val,by rw [train,count]; exact c.tile.isLt⟩

def channelValue (e : Bool) (c : Channel a n) :=
  signal P (train K e) ξ c.rect c.side c.first c.last c.phase .internal c.tile.val

theorem channel_formula (hc : Continuous P.b) (e : Bool) (c : Channel a n) :
    channelValue P K ξ e c =
    output P.L c.phase ((train K e).points.get (channelIndex K e c)) :=
  internal_signal P (train K e) ξ (channelIndex K e c) c.rect c.side hc c.orientation
    c.ordered c.within c.positive c.phase

theorem channel_gap (hc : Continuous P.b) (c : Channel a n) :
    |channelValue P K ξ true c - channelValue P K ξ false c| = j c.phase*d/2 := by
  have hv : |(train K true).points.get (channelIndex K true c) -
      (train K false).points.get (channelIndex K false c)| = d :=
    (tile_distance K.pos n x true).get (channelIndex K true c).isLt (channelIndex K false c).isLt
  have hv' (p q : ℝ) : output P.L c.phase p-output P.L c.phase q=j c.phase*(p-q)/2 := by
    unfold output
    ring
  rw [channel_formula P K ξ hc true,channel_formula P K ξ hc false,
    hv',abs_div,abs_mul,hv,abs_of_pos (SlipShock.j_pos _),abs_of_pos (by norm_num : (0:ℝ)<2)]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.append_distance
#print axioms Kasumi.BuriedWeak.tile_distance
#print axioms Kasumi.BuriedWeak.channel_formula
#print axioms Kasumi.BuriedWeak.channel_gap
