import BuriedInformation

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {n : ℕ} {S T : Train a}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (t : ℝ)
variable {N : ℕ} (ha : a.lo < a.hi) (hn : 1 ≤ n) (hN : n < N)
  (ht : t ∈ Ioc 0 (window a))

include hN in
theorem ring_matches (φ ψ : ℝ) :
    Matches n (ringTrain a N φ) (ringTrain a N ψ) :=
  fun m hm => grid_power N φ ψ _ _ m (hm.trans_lt hN)

include hn hN in
theorem ring_history (φ ψ : ℝ) :
    history D b y α L hL (ringTrain a N φ) n =
      history D b y α L hL (ringTrain a N ψ) n :=
  same_information D b y α L hL (ring_matches hN _ _) hn

theorem ring_rate (h : 1 < N) :
    testSum (ringTrain a N 0).points rate - testSum (ringTrain a N π).points rate =
      16*splitRate a N := by
  have hm := ring_matches (a:=a) h 0 π 1 le_rfl
  simp only [powers,pow_one] at hm
  rw [rates_rewritten,rates_rewritten,←separated_sums a N (by omega)]
  simp only [one_mul,test_add,test_constant,ring_count,hm]
  ring

include ht in
theorem ring_gap (h : 1 < N) :
    readShock D b y α L hL (ringTrain a N 0) t -
      readShock D b y α L hL (ringTrain a N π) t = 64*t*splitRate a N := by
  have hv : t ∈ Icc 0 (window a) := ⟨ht.1.le,ht.2⟩
  rw [shock_sum _ _ _ _ _ _ _ _ hv,shock_sum _ _ _ _ _ _ _ _ hv,←mul_sub,ring_rate h]
  ring

include ht ha hn in
theorem necessary_sufficient (h : 0 < N) :
    (∃ estimate : History a n → ℝ, ∀ T : Train a, T.points.length = N →
      estimate (history D b y α L hL T n) = readShock D b y α L hL T t) ↔ N ≤ n := by
  constructor
  · rintro ⟨estimate,he⟩
    by_contra! hu
    have hh := ring_gap (a:=a) D b y α L hL t ht (hn.trans_lt hu)
    rw [←he _ (ring_count a N 0),←he _ (ring_count a N π),
      ring_history D b y α L hL hn hu 0 π,sub_self] at hh
    have hv := split_positive a N h ha
    have hw := ht.1
    exact (show 0 < 64*t*splitRate a N by positivity).ne hh
  intro hm
  refine ⟨readHistory 0 t,fun T hT => ?_⟩
  exact (from_history D b y α L hL T t le_rfl ⟨ht.1.le,ht.2⟩ (by omega) (hT.le.trans hm)).symm

end Kasumi.Buried
#print axioms Kasumi.Buried.ring_matches
#print axioms Kasumi.Buried.ring_history
#print axioms Kasumi.Buried.ring_rate
#print axioms Kasumi.Buried.ring_gap
#print axioms Kasumi.Buried.necessary_sufficient
