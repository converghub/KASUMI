import InteractionSquare
import InteractionFlux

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

open Real

def squareRoot {J : Set ℝ} (U : Jet J) (h : ∀ t ∈ J, ∀ x, 0 < U.val t x) : Jet J where
  val t x := √(U.val t x)
  dt t x := U.dt t x/(2*√(U.val t x))
  dx t x := U.dx t x/(2*√(U.val t x))
  cv t ht x := (U.cv t ht x).sqrt
  ct t ht x := (U.ct t ht x).div (continuousAt_const.mul (U.cv t ht x).sqrt)
    (mul_pos (by norm_num) (sqrt_pos_of_pos (h t ht x))).ne'
  cx t ht x := (U.cx t ht x).div (continuousAt_const.mul (U.cv t ht x).sqrt)
    (mul_pos (by norm_num) (sqrt_pos_of_pos (h t ht x))).ne'
  chain := by
    intro a b z v d hz ha hb
    convert (U.chain hz ha hb).sqrt (h _ hz _).ne' using 1
    ring

def spread (a : Range) : Jet (times a) := timeOnly thin (fun z => -thin z*thin z)
  (fun _ ht => Buried.density_change ht.1) (fun _ ht => thin_jet ht)

def tag (a : Range) (p r : ℝ) : Jet (times a) where
  val _ x := label a p (r*x)
  dt _ _ := 0
  dx _ x := slope a p (r*x)*r
  cv _ _ _ := ((label_cont a p).comp (continuous_const.mul continuous_snd)).continuousAt
  ct _ _ _ := continuousAt_const
  cx _ _ _ := (((slope_cont a p).comp (continuous_const.mul continuous_snd)).mul
    continuous_const).continuousAt
  chain := by
    intro a₀ b z v d _ _ hb
    rw [zero_mul,zero_add,mul_assoc]
    exact (label_deriv a p (r*b z)).comp z (hb.const_mul r)

def calmJet (a : Range) (p θ : ℝ) : Jet (times a) :=
  con (seed a p)+con (4*θ)*logarithm (spread a) (fun t _ => thin_pos t)

def wakeJet (a : Range) (p r : ℝ) : Jet (times a) :=
  calmJet a p (postT p)+con (4*jump p)*logarithm (tag a p r)
    (fun _ x => label_pos a p (r*x))

theorem calm_val (a : Range) (p θ t x : ℝ) : (calmJet a p θ).val t x = calm a p θ t := rfl

theorem wake_val (a : Range) (p r t x : ℝ) : (wakeJet a p r).val t x = wake a p t (r*x) := rfl

end Kasumi.Interaction
#print axioms Kasumi.Interaction.calm_val
#print axioms Kasumi.Interaction.wake_val
