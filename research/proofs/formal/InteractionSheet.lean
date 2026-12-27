import InteractionSurface
import InteractionAxesCont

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

variable (P : FlowData) (i : I) (m : Kind) (φ : Test4) (B : Rect) (T : Buried.Train a)
    (ξ t₀ t₁ : ℝ)

def track (κ : ℝ → ℝ → ℝ) (a : Range) (p c r : ℝ) :=
  ∫ t in t₀..t₁, κ p t * BuriedWeak.across B (fun u => φ.val ((t,lab P.D c r t (core a p t)),u))

def pairTrack (κ : ℝ → ℝ → ℝ) (a : Range) (p c : ℝ) :=
  track P φ B t₀ t₁ κ a p c 1 + track P φ B t₀ t₁ κ a p c (-1)

def singular (κ : ℝ → ℝ → ℝ) :=
  ∑ k : Index T, pairTrack P φ B t₀ t₁ κ a (T.points.get k) (site ξ k.val)

def pulses := singular P φ B T ξ t₀ t₁ (fun p t => atom P.L i p t m)

theorem atom_cont (p : ℝ) : Continuous (fun t => atom P.L i p t m) := by
  have hh := continuous_thin
  cases m <;> simp only [atom,reversible,irreversible,generated] <;> fun_prop

variable (a : Range) (p c r : ℝ)

theorem track_cont :
    Continuous fun q : Cross × ℝ =>
      atom P.L i p q.2 m * φ.val ((q.2,lab P.D c r q.2 (core a p q.2)),q.1) := by
  have h : Continuous (fun t => lab P.D c r t (core a p t)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (vary_core a p))
  exact ((atom_cont P i m p).comp continuous_snd).mul ((test_cont φ).comp
    ((continuous_snd.prodMk (h.comp continuous_snd)).prodMk continuous_fst))

theorem continuousPulse :
    Continuous (fun u => pulse P.D c r P.L i m (restrict φ u) t₀ t₁ a p) :=
  parameter (f:=fun u t => atom P.L i p t m * φ.val ((t,lab P.D c r t (core a p t)),u))
    (track_cont P i m φ a p c r) t₀ t₁

theorem averagePulse :
    BuriedWeak.across B (fun u => pulse P.D c r P.L i m (restrict φ u) t₀ t₁ a p) =
      track P φ B t₀ t₁ (fun p t => atom P.L i p t m) a p c r := by
  rw [show BuriedWeak.across B (fun u => pulse P.D c r P.L i m (restrict φ u) t₀ t₁ a p) =
        (∫ t in t₀..t₁, BuriedWeak.across B
          (fun u => atom P.L i p t m * φ.val ((t,lab P.D c r t (core a p t)),u))) from
      across_oriented B
        (f:=fun u t => atom P.L i p t m * φ.val ((t,lab P.D c r t (core a p t)),u))
        (track_cont P i m φ a p c r) t₀ t₁]
  simp only [across_mul,track]


theorem test_track_cont :
    Continuous (fun t => BuriedWeak.across B
      (fun u => φ.val ((t,lab P.D c r t (core a p t)),u))) := by
  have h : Continuous (fun t => lab P.D c r t (core a p t)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (vary_core a p))
  exact across_cont B (f:=fun t u => φ.val ((t,lab P.D c r t (core a p t)),u))
    ((test_cont φ).comp ((continuous_fst.prodMk (h.comp continuous_fst)).prodMk continuous_snd))

theorem track_add {f k : ℝ → ℝ → ℝ} (hf : Continuous (f p)) (hk : Continuous (k p)) :
    track P φ B t₀ t₁ (fun p t => f p t+k p t) a p c r =
    track P φ B t₀ t₁ f a p c r + track P φ B t₀ t₁ k a p c r := by
  have h := test_track_cont P φ B a p c r
  simp only [track,add_mul]
  exact intervalIntegral.integral_add ((hf.mul h).intervalIntegrable _ _)
    ((hk.mul h).intervalIntegrable _ _)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.atom_cont
#print axioms Kasumi.Interaction.track_cont
#print axioms Kasumi.Interaction.continuousPulse
#print axioms Kasumi.Interaction.averagePulse
#print axioms Kasumi.Interaction.test_track_cont
#print axioms Kasumi.Interaction.track_add
