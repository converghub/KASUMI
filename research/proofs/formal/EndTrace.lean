import Wave3D
import WaveBudget
import StableHeat

/-! Two exterior velocity differences replace shock-side derivatives.
The distance traversed upstream and downstream is not needed separately.
All observation formulae refer to the normalized Wave3D family. -/
noncomputable section
namespace Kasumi.EndTrace
open Real Wave3D Slab StableHeat
open Amplify (Side Z den planar)
open SlipShock (I)
open SlipLink (g)
open ShearLift (frame V)
open MovingPatch (Patch)

def readSlip (W : Patch I V SlipShock.A) (t x : ℝ) :=
  ((W.q t x 0).v 1 - (W.q t x 1).v 1) / √6
def ratio (E p q : ℝ) := E*q*(1-p) / (p*(1+q))
def decode (E p q : ℝ) := (1-ratio E p q)/(1+ratio E p q)
def shockRate (E p q : ℝ) := H (clip (decode E p q))
def dragRate (p q : ℝ) := 6*(p^2-q^2)
def record (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D z : ℝ) (C : ℝ → ℝ → ℝ)
    (h : I → I → ℝ) (y a b l d : ℝ) :=
  book (g L hL) (frame (planar D)) (patch 1 D z C h y) (patch (-1) D z C h y) a b l 0 d

variable {a b d l r z x : ℝ} (hz : 0 < z) (hb : z < 1)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D : ℝ)
    (C : ℝ → ℝ → ℝ) (h : I → I → ℝ) (y : ℝ)

theorem ratio_pos {E p q : ℝ} (he : 0 ≤ E) (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) :
    0 ≤ ratio E p q := by
  unfold ratio
  have := sub_nonneg.mpr hu
  positivity

include hz hb

theorem slip (hs : Side r x) (t : ℝ) :
    readSlip (patch r D z C h y) t x = Z r z x := by
  have hv (i : I) : ((patch r D z C h y).q t x i).v 1 =
      SlipShock.s i * Real.sqrt 6 * Z r z x + Pulse.wave r z (C y) t x := by
    have hi := (SlipLink.unpack D (Pulse.wave r z (C y) t x) z (Amplify.coord r z x)
      (Amplify.sign hs) (Amplify.argument hz hb hs).1 (Amplify.argument hz hb hs).2 i).2.2
    rw [Amplify.reduce] at hi
    exact congrFun hi 1
  rw [readSlip,hv,hv,div_eq_iff (by positivity)]
  norm_num [SlipShock.s]
  ring

theorem cancel_distances (hl : l ≤ 0) (hd : 0 ≤ d) :
    ratio (exp (d-l)) (Z 1 z l) (Z (-1) z d) = (1-z)/(1+z) := by
  have h1 := (Amplify.bounds hz hb (r:=1) (x:=l) (.inl ⟨rfl,hl⟩)).1
  have h2 := (Amplify.bounds hz hb (r:=-1) (x:=d) (.inr ⟨rfl,hd⟩)).1
  have h3 := hz.trans (Amplify.above hz hb (r:=1) (x:=l) (.inl ⟨rfl,hl⟩))
  have h4 := hz.trans (Amplify.above hz hb (r:=-1) (x:=d) (.inr ⟨rfl,hd⟩))
  rw [ratio,div_eq_div_iff (by positivity) (by positivity),exp_sub,Z,Z]
  field_simp
  unfold den
  ring

theorem inverse (hl : l ≤ 0) (hd : 0 ≤ d) :
    decode (exp (d-l)) (Z 1 z l) (Z (-1) z d) = z := by
  have h1 : 0 < 1-z := by linarith
  rw [decode,cancel_distances hz hb hl hd,div_eq_iff (by positivity)]
  field_simp
  ring

theorem amounts (a b : ℝ) (hl : l ≤ 0) (hd : 0 ≤ d) :
    let B := record L hL D z C h y a b l d
    B.change = 0 ∧ B.shock = (b-a)*H z ∧ B.drag = (b-a)*dragRate (Z 1 z l) (Z (-1) z d) := by
  dsimp only [record,patch]
  rw [Wave3D.book_eq]
  exact ⟨WaveBudget.zero_change hz hb L hL D (C y) h a b hl hd,
    WaveBudget.shock_eq hz hb L hL D (C y) h a b l d,by
      rw [family,family,WaveBudget.drag_eq hz hb L hL D (C y) h a b hl hd,dragRate]
      ring⟩

theorem reconstruct (a b : ℝ) (hl : l ≤ 0) (hd : 0 ≤ d) (t₁ t₂ : ℝ) :
    let B := record L hL D z C h y a b l d
    let p := readSlip (patch 1 D z C h y) t₁ l
    let q := readSlip (patch (-1) D z C h y) t₂ d
    decode (exp (d-l)) p q = z ∧
    B.shock = (b-a)*shockRate (exp (d-l)) p q ∧ B.drag = (b-a)*dragRate p q := by
  dsimp only
  rw [slip hz hb D C h y (.inl ⟨rfl,hl⟩),slip hz hb D C h y (.inr ⟨rfl,hd⟩),shockRate,
    inverse hz hb hl hd,clip,min_eq_left hb.le,max_eq_right hz.le]
  exact ⟨rfl,(amounts hz hb L hL D C h y a b hl hd).2⟩

end Kasumi.EndTrace
#print axioms Kasumi.EndTrace.ratio_pos
#print axioms Kasumi.EndTrace.slip
#print axioms Kasumi.EndTrace.cancel_distances
#print axioms Kasumi.EndTrace.inverse
#print axioms Kasumi.EndTrace.amounts
#print axioms Kasumi.EndTrace.reconstruct
