import FanChartDomain

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedWeak (Test4 Event Cross Rect Wall τ ex ey ez partialAt test_cont derivative_cont
  twoD lab weak_strip across_sub across_add across_interval across_moving across_eq
  ray yAxis zAxis stream Kind times fixed shock contact movingEdge)
open EulerRay (Axis)
open StiffPhase (EOS)
local notation "rectI" => BuriedWeak.across

variable {a : Range} {p t : ℝ} (h : Admits a p)
variable (D B α c r : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)
variable (φ : Test4) (R : Rect)
variable {t₀ t₁ : ℝ} (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)

open Buried (Train)
open BuriedWeak (Index site finish ok conservative)
variable (T : Train a) (ξ : ℝ)

open BuriedWeak (IntegralAt integral_congr_on bridge shifted reflected boundary)

abbrev Mosaic := ℝ → ℝ → Field

def splitAt (d : Wall) (A B : Mosaic) : Mosaic :=
  fun t x => if x ≤ d.pos t then A t x else B t x

def branches : Mosaic :=
  splitAt movingEdge
    (splitAt (contact a p)
      (splitAt (BuriedWeak.shock a p) (fun _ _ => middle h α r) (fun _ _ => inlet h α r))
      (fun _ _ => buffer a p α r)) (fun _ _ => outerLayer r)

def readMosaic (A : Mosaic) : Density2 :=
  fun b t x => readSlab D c r φ R (flowOn D B L hL i m (A t x)) b t x

include ht
theorem glue_mosaic {l d u : Wall} {U W : Mosaic} {A C : ℝ}
    (ha : Domain l.pos d.pos (readMosaic D B c r L hL i m φ R U) t₀ t₁ A)
    (hb : Domain d.pos u.pos (readMosaic D B c r L hL i m φ R W) t₀ t₁ C)
    (hl : ∀ t ∈ Icc t₀ t₁, l.pos t ≤ d.pos t) (hu : ∀ t ∈ Icc t₀ t₁, d.pos t ≤ u.pos t) :
    Domain l.pos u.pos (readMosaic D B c r L hL i m φ R (splitAt d U W)) t₀ t₁ (A+C) := by
  apply adjacent_domain ht ha hb hl hu
  intro b t _ x
  simp only [readMosaic,splitAt]
  split <;> rfl

include hj hr
theorem radial_domain :
    Domain (fun _ => 0) (fun _ => 2) (readMosaic D B c r L hL i m φ R (branches h α r))
      t₀ t₁ (halfWeak h D B α c r L hL i m φ R t₀ t₁) := by
  have hx {x : ℝ} (e : 0 ≤ x) : 0 ≤ r*(r*x) := by rw [←mul_assoc,←sq,hr,one_mul]; exact e
  have hd := covered_domain D B c r L hL i m φ R ht hj (midChart D B i h α r)
    (BuriedWeak.fixed 0) (BuriedWeak.shock a p)
    (fun _ e => (BuriedWeak.ordered h e).1.le)
    (fun _ e _ k v => mid_covers D B i h e α r v (hx k.1)) (fun _ e => middle_scale h e α r)
    (fun _ e _ k => middle_local h e α r hr _ (hx k.1))
  have he := covered_domain D B c r L hL i m φ R ht hj (inletChart D B i h α r)
    (BuriedWeak.shock a p) (contact a p)
    (fun _ e => (BuriedWeak.ordered h e).2.1.le)
    (fun _ e _ _ v => inlet_covers D B i h e α r v _) (fun _ e => inlet_scale h e α r)
    (fun _ e _ _ => inlet_local h e α r hr _)
  have hf := covered_domain D B c r L hL i m φ R ht hj (bufferChart D B i α r a p)
    (contact a p) movingEdge (fun _ e => (BuriedWeak.ordered h e).2.2.1.le)
    (fun _ e _ _ v => buffer_covers D B i h e α r v _) (fun _ e => buffer_scale e α r p)
    (fun _ e _ _ => buffer_local h e α r hr _)
  have hg := covered_domain D B c r L hL i m φ R ht hj (edgeChart D B i r)
    movingEdge (BuriedWeak.fixed 2) (fun _ e => (BuriedWeak.ordered h e).2.2.2.le)
    (fun _ e _ _ v => edge_covers D B i e r v _) (fun _ e => outer_scale e r)
    (fun _ e _ _ => outer_local e r hr _)
  have g₁ := glue_mosaic D B c r L hL i m φ R ht
    (U:=fun _ _ => middle h α r) (W:=fun _ _ => inlet h α r) hd he
    (fun _ e => (BuriedWeak.ordered h (hj e)).1.le)
    (fun _ e => (BuriedWeak.ordered h (hj e)).2.1.le)
  have g₂ := glue_mosaic D B c r L hL i m φ R ht (W:=fun _ _ => buffer a p α r) g₁ hf
    (fun _ e => ((BuriedWeak.ordered h (hj e)).1.trans (BuriedWeak.ordered h (hj e)).2.1).le)
    (fun _ e => (BuriedWeak.ordered h (hj e)).2.2.1.le)
  exact glue_mosaic D B c r L hL i m φ R ht (W:=fun _ _ => outerLayer r) g₂ hg
    (fun _ e => ((BuriedWeak.ordered h (hj e)).1.trans
      ((BuriedWeak.ordered h (hj e)).2.1.trans (BuriedWeak.ordered h (hj e)).2.2.1)).le)
    (fun _ e => (BuriedWeak.ordered h (hj e)).2.2.2.le)

end Kasumi.Fan
#print axioms Kasumi.Fan.glue_mosaic
#print axioms Kasumi.Fan.radial_domain
