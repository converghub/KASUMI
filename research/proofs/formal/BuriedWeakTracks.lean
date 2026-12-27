import BuriedWeakAverage

/-! The singular measure is written with physical time and transverse area as reference variables on each moving shock sheet. -/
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

variable (P : Setup) (i : I) (m : Kind) (φ : Test4) (B : Rect) (T : Train a)
    (ξ t₀ t₁ : ℝ)

def track (a : Range) (p c r : ℝ) :=
  ∫ t in t₀..t₁, BuriedWeak.across B (fun u => φ.val ((t,lab P.D c r t (core a p t)),u))

def pairTrack (a : Range) (p c : ℝ) :=
  track P φ B t₀ t₁ a p c 1 + track P φ B t₀ t₁ a p c (-1)

def singular (κ : ℝ → ℝ) :=
  ∑ k : Index T, κ (T.points.get k) *
    pairTrack P φ B t₀ t₁ a (T.points.get k) (site ξ k.val)

def pulses := singular P φ B T ξ t₀ t₁ (fun p => atom P.L i p m)

theorem across_mul (A : ℝ) (f : Cross → ℝ) :
    BuriedWeak.across B (fun u => A*f u) = A*BuriedWeak.across B f := by
  simp only [BuriedWeak.across,intervalIntegral.integral_const_mul]

variable (a : Range) (p c r : ℝ)

theorem track_cont :
    Continuous fun q : Cross × ℝ =>
      atom P.L i p m * φ.val ((q.2,lab P.D c r q.2 (core a p q.2)),q.1) := by
  have h : Continuous (fun t => lab P.D c r t (core a p t)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (vary_core a p))
  exact continuous_const.mul ((test_cont φ).comp
    ((continuous_snd.prodMk (h.comp continuous_snd)).prodMk continuous_fst))

theorem continuousPulse :
    Continuous (fun u => pulse P.D c r P.L i m (restrict φ u) t₀ t₁ a p) :=
  parameter (f:=fun u t => atom P.L i p m * φ.val ((t,lab P.D c r t (core a p t)),u))
    (track_cont P i m φ a p c r) t₀ t₁

theorem averagePulse :
    BuriedWeak.across B (fun u => pulse P.D c r P.L i m (restrict φ u) t₀ t₁ a p) =
      atom P.L i p m * track P φ B t₀ t₁ a p c r := by
  rw [show BuriedWeak.across B (fun u => pulse P.D c r P.L i m (restrict φ u) t₀ t₁ a p) =
        (∫ t in t₀..t₁, BuriedWeak.across B
          (fun u => atom P.L i p m * φ.val ((t,lab P.D c r t (core a p t)),u))) from
      across_oriented B
        (f:=fun u t => atom P.L i p m * φ.val ((t,lab P.D c r t (core a p t)),u))
        (track_cont P i m φ a p c r) t₀ t₁]
  simp only [across_mul,intervalIntegral.integral_const_mul,track]

theorem continuousPairPulse :
    Continuous (fun u => pairMass P i m (restrict φ u) a p c t₀ t₁) :=
  (continuousPulse P i m φ t₀ t₁ a p c 1).add (continuousPulse P i m φ t₀ t₁ a p c (-1))

theorem averagePairPulse :
    BuriedWeak.across B (fun u => pairMass P i m (restrict φ u) a p c t₀ t₁) =
      atom P.L i p m * pairTrack P φ B t₀ t₁ a p c := by
  unfold pairMass pairTrack
  rw [across_add B (continuousPulse P i m φ t₀ t₁ a p c 1)
      (continuousPulse P i m φ t₀ t₁ a p c (-1)),averagePulse,averagePulse,mul_add]

theorem pulses_continuous :
    Continuous fun u => trainPulse P i m (restrict φ u) T ξ t₀ t₁ :=
  continuous_finset_sum _ fun _ _ => continuousPairPulse P i m φ t₀ t₁ _ _ _

theorem average_pulses :
    BuriedWeak.across B (fun u => trainPulse P i m (restrict φ u) T ξ t₀ t₁) =
      pulses P i m φ B T ξ t₀ t₁ := by
  unfold trainPulse pulses singular
  rw [across_sum B Finset.univ
    (f:=fun k : Index T => fun u => pairMass P i m (restrict φ u) _ (T.points.get k)
      (site ξ k.val) t₀ t₁)
    (fun k _ => continuousPairPulse P i m φ t₀ t₁ _ _ _)]
  exact Finset.sum_congr rfl fun k _ => averagePairPulse P i m φ B t₀ t₁ _ _ _

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.across_mul
#print axioms Kasumi.BuriedWeak.track_cont
#print axioms Kasumi.BuriedWeak.continuousPulse
#print axioms Kasumi.BuriedWeak.averagePulse
#print axioms Kasumi.BuriedWeak.continuousPairPulse
#print axioms Kasumi.BuriedWeak.averagePairPulse
#print axioms Kasumi.BuriedWeak.pulses_continuous
#print axioms Kasumi.BuriedWeak.average_pulses
