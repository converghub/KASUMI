import BuriedFVObservation

/-! Exact deterministic minimax risk for arbitrary postprocessing of the entire conservative history. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

variable (b : ℝ → ℝ) (y : ℝ) (T : Train a)

theorem extrema (a : Range) (N : ℕ) (t : ℝ) (f : ℝ → ℝ → ℝ) (c : ℝ)
    (hf : f a.lo t ≤ f a.hi t) :
    worst (N*f a.lo t) (N*f a.hi t) c =
      N*radEnds a f t + |c-N*avgEnds a f t| := by
  have hh := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg N)
  rw [Buried.radius,abs_of_nonpos (sub_nonpos.mpr hh),radEnds,avgEnds]
  rw [show (N*f a.lo t+N*f a.hi t)/2 = N*((f a.lo t+f a.hi t)/2) by ring]
  ring

variable (N : ℕ) (est : Data a → ℝ) (ε : ℝ)
theorem minimax {f : ℝ → ℝ → ℝ}
    (he : ∀ p, Admits a p → f p t ∈ Icc (f a.lo t) (f a.hi t)) :
    (∀ S : Train a, S.points.length=N →
      |testSum S.points (fun p => f p t)-est (observation D α L hL b S)| ≤ ε) ↔
      N*radEnds a f t +
        |est (observation D α L hL b (replicate N (lower_admits a)))-N*avgEnds a f t| ≤ ε := by
  constructor
  · intro hh
    have hlo := hh _ (copies N (lower_admits a))
    have hhi := hh _ (copies N (upper_admits a))
    rw [copied_sum] at hlo
    rw [copied_sum,same_data D α L hL b _ ((copies N (upper_admits a)).trans
        (copies N (lower_admits a)).symm)] at hhi
    rw [←extrema a N t f _ (he _ (lower_admits a)).2]
    exact max_le hlo hhi
  intro hh S hs
  rw [same_data D α L hL b _ (hs.trans (copies N (lower_admits a)).symm)]
  have hu := sum_prior S he
  rw [hs] at hu
  apply (abs_sub_le _ (N*avgEnds a f t) _).trans
  rw [abs_sub_comm (N*avgEnds a f t)]
  exact (add_le_add hu le_rfl).trans hh

theorem actual_minimax (ht : 0 ≤ t) :
    (∀ S : Train a, S.points.length=N →
      |gross S t-est (observation D α L hL b S)| ≤ ε) ↔
      N*(2*t*(a.hi-a.lo)) +
        |est (observation D α L hL b (replicate N (lower_admits a)))-N*avgEnds a actual t| ≤ ε := by
  simp only [gross_as_sum,←(rad_sum a t).2]
  exact minimax D α L hL b N est ε (fun _ h => (prior_bounds h ht).1)

theorem spatial_minimax (w : Schedule a H) :
    (∀ S : Train a, S.points.length=N →
      |trainSpace S H-est (observation D α L hL b S)| ≤ ε) ↔
      N*(2*H.sum*(a.hi-a.lo)) +
        |est (observation D α L hL b (replicate N (lower_admits a))) -
          N*(changeExact a H.sum-avgEnds a actual H.sum)| ≤ ε := by
  have he := actual_minimax D α L hL b N (fun Q => N*changeExact a H.sum-est Q)
    ε (allowed_time w).1
  rw [show ∀ z : ℝ, N*changeExact a H.sum-z-N*avgEnds a actual H.sum =
      -(z-N*(changeExact a H.sum-avgEnds a actual H.sum)) from fun z => by ring,
    abs_neg] at he
  rw [←he]
  refine forall_congr' fun S => imp_congr_right fun hs => ?_
  rw [trainSpace,hs,abs_sub_comm (gross S _)]
  rw [sub_right_comm]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.extrema
#print axioms Kasumi.BuriedFV.minimax
#print axioms Kasumi.BuriedFV.actual_minimax
#print axioms Kasumi.BuriedFV.spatial_minimax
