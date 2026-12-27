import FanRadialDomain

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

abbrev Sample := Field × ℝ
abbrev AtlasAt := ℝ → ℝ → Sample

def sideSample : AtlasAt :=
  fun t X => (branches h α r t (r*(X-(c+D*t))),X-(c+D*t))

def tileSample : AtlasAt :=
  fun t X => if X ≤ c+D*t then sideSample h D α c (-1) t X else sideSample h D α c 1 t X

def testedSample (Q : AtlasAt) : Density2 :=
  fun b t X => kernelLab D φ R (flowOn D B L hL i m (Q t X).1) b t X (Q t X).2

include ht hj
theorem left_domain :
    Domain (fun t => c+D*t-2) (fun t => c+D*t)
      (testedSample D B L hL i m φ R (sideSample h D α c (-1)))
      t₀ t₁ (halfWeak h D B α c (-1) L hL i m φ R t₀ t₁) := by
  have hh := radial_domain h D B α c (-1) L hL i m φ R (by norm_num) ht hj
  apply remap ht hh
  intro b t e
  apply integral_congr_on (by linarith)
    (reflected (f:=readMosaic D B c (-1) L hL i m φ R (branches h α (-1)) b t)
      ⟨hh.finite b t e,rfl⟩ (c+D*t))
  intro X _
  simp only [testedSample,sideSample,readMosaic,readSlab,lab,neg_one_mul,neg_sub,add_sub_cancel]

theorem right_domain :
    Domain (fun t => c+D*t) (fun t => c+D*t+2)
      (testedSample D B L hL i m φ R (sideSample h D α c 1))
      t₀ t₁ (halfWeak h D B α c 1 L hL i m φ R t₀ t₁) := by
  have hh := radial_domain h D B α c 1 L hL i m φ R (by norm_num) ht hj
  apply remap ht hh
  intro b t e
  apply integral_congr_on (by linarith)
    (shifted (f:=readMosaic D B c 1 L hL i m φ R (branches h α 1) b t)
      ⟨hh.finite b t e,rfl⟩ (c+D*t))
  intro X _
  simp only [testedSample,sideSample,readMosaic,readSlab,lab,one_mul,add_sub_cancel]

theorem tile_domain :
    Domain (fun t => c+D*t-2) (fun t => c+D*t+2)
      (testedSample D B L hL i m φ R (tileSample h D α c))
      t₀ t₁ (bothWeak h D B α c L hL i m φ R t₀ t₁) := by
  rw [bothWeak,add_comm (halfWeak ..)]
  apply adjacent_domain ht (left_domain h D B α c L hL i m φ R ht hj)
    (right_domain h D B α c L hL i m φ R ht hj) (fun _ _ => by linarith) (fun _ _ => by linarith)
  intro b t _ X
  simp only [testedSample,tileSample]
  split <;> rfl

end Kasumi.Fan
#print axioms Kasumi.Fan.left_domain
#print axioms Kasumi.Fan.right_domain
#print axioms Kasumi.Fan.tile_domain
