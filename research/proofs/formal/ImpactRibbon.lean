import ImpactBath
import ImpactPlate
import ImpactTest

/-! A row of gas waves plus liquid and solid pieces. The same chart
geometry is used in both strips and for each constituent. A gas entry
can contain a full expansion fan. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

inductive Ribbon
  | gas (R : Row)
  | liquid (l r : Line) (a : Fluid) (u : ℝ)
  | solid (l r : Line) (A : Solid.Material) (v : ℝ)
  | join (L R : Ribbon) (work heat : ℝ)

def sheet (d : Setup) (b i : Bool) : Ribbon → Row
  | .gas R => R
  | .liquid l r a u => .cell l r (wet d a u b i)
  | .solid l r A v => .cell l r (plate d A v b)
  | .join L R c q => (sheet d b i L).join (sheet d b i R) c q

def water (f : Line → Line → ℝ) : Ribbon → ℝ
  | .gas _ => 0
  | .liquid l r a _ => a.ρ * f l r
  | .solid .. => 0
  | .join L R _ _ => water f L + water f R

def steel (f : Line → Line → ℝ) : Ribbon → ℝ
  | .gas _ => 0
  | .liquid .. => 0
  | .solid l r A v => (A.ρ / Solid.stretchRatio A v) * f l r
  | .join L R _ _ => steel f L + steel f R

def RegularFlux (B : Body) := ∀ j : Channel, ∀ k, ContDiff ℝ 1 (j.flow B k)

def UniformY : Row → Prop
  | .cell _ _ B => ∀ (j : Channel) (z : X), j.flow B 2 (lip false z) = j.flow B 2 (lip true z)
  | .join L R _ _ => UniformY L ∧ UniformY R

def Valid (d : Setup) (a e : ℝ) : Ribbon → Prop
  | .gas R => R.valid a e ∧ UniformY R ∧ RegularFlux R.first ∧ RegularFlux R.last
  | .liquid l r _ _ => Ordered a e l r
  | .solid l r A v => Ordered a e l r ∧ v < A.c
  | .join L R c q => Valid d a e L ∧ Valid d a e R ∧ ∀ b i,
      (sheet d b i L).east = (sheet d b i R).west ∧
      OnFace a (sheet d b i L).east (sheet d b i L).last (sheet d b i R).first c q

def Joined (φ : Bool → Scalar) := ∀ z : X, φ false (lip false z) = φ true (lip true z)

def seamArea (a e : ℝ) (φ : Bool → Scalar) (l r : Line) :=
  ∫ y in footprint a e, width l r (y 0) * φ false (chart l r ((2 : Slot).insertNth 1 y))

def inner (a e : ℝ) (j : Channel) (φ : Scalar) (b : Bool) (R : Row) :=
  R.volume fun l r B => side a e l r (test φ (j.flow B)) 2 (if b then 0 else 1)

def exterior (a e : ℝ) (j : Channel) (φ : Scalar) (b : Bool) (R : Row) :=
  R.right a e j φ - R.left a e j φ + R.volume (fun l r B =>
    let C := test φ (j.flow B)
    sign b * side a e l r C 2 (if b then 1 else 0) +
    (side a e l r C 3 1 - side a e l r C 3 0))

theorem split_outward (a e : ℝ) (j : Channel) (φ : Scalar) (b : Bool) (R : Row) :
    R.outward a e j φ = exterior a e j φ b R - sign b * inner a e j φ b R := by
  have split (T : Row) : T.side a e j φ =
      T.volume (fun l r B =>
        let C := test φ (j.flow B)
        sign b * side a e l r C 2 (if b then 1 else 0) +
        (side a e l r C 3 1 - side a e l r C 3 0)) - sign b * inner a e j φ b T := by
    induction T with
    | cell l r B =>
      cases b <;> simp [Row.side,Row.volume,inner,sign,walls] <;> ring
    | join L R c q hL hR =>
      simp only [Row.side,Row.volume,inner] at hL hR ⊢
      linear_combination hL + hR
  rw [Row.outward,split,exterior,add_sub_assoc]

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.split_outward
