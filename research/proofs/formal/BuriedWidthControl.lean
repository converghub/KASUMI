import BuriedRebase

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {N : ℕ} {S T : Train a}

open Extremal
theorem product_eq_origin (S : Train a) : product S = (prodP S.points).coeff 0 := by
  have h := reverse_coeff S.points S.points.length le_rfl
  rwa [Nat.sub_self,eq_comm] at h

theorem amplitude_le {b : Range} (hb : b.lo=a.lo)
    (h : amplitude a N ≤ amplitude b N) (hN : 0 < N) : a.hi ≤ b.hi := by
  have hv : 0 < 4*(N:ℝ) := by positivity
  unfold amplitude at h
  have he := le_of_mul_le_mul_left h hv
  by_contra! hx
  have h1 : 0 ≤ span b/2 := by unfold span; linarith only [b.valid]
  have h2 : span b/2 < span a/2 := by unfold span; linarith only [hb,hx]
  exact not_le_of_gt (pow_lt_pow_left₀ h2 h1 hN.ne') he

theorem interior_max (ha : a.lo < a.hi) (hn : 2 ≤ N)
    (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) (hg : inverse T < inverse S)
    (small : ∃ U : Finset ℝ, U.card ≤ N-1 ∧
      ∀ p ∈ S.points ++ T.points, p ∈ Ioo a.lo a.hi → p ∈ U) :
    |lastGap N S T| = amplitude a N := by
  have he := finite_gap ha hn hs ht hm hg small
  obtain ⟨h1,h2⟩ := equality ha hn hs ht hm he
  have hN : 0 < N := by omega
  rw [gap_abs hN hs ht hm,←last_ring (a:=a) hN,
    gap_abs hN (ring_count ..) (ring_count ..) (ring_matches (by omega) 0 π)]
  simp only [product_eq_origin,h1,h2]

theorem fit_range {b : Range} (ha : a.lo < a.hi) (hn : 2 ≤ N)
    (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) (hg : inverse T < inverse S)
    (small : ∃ U : Finset ℝ, U.card ≤ N-1 ∧
      ∀ p ∈ S.points ++ T.points, p ∈ Ioo a.lo a.hi → p ∈ U)
    (hl : b.lo=a.lo) (hb : b.lo < b.hi)
    (h : |lastGap N S T| ≤ amplitude b N) :
    inverse S-inverse T ≤ splitRate b N := by
  rw [interior_max ha hn hs ht hm hg small] at h
  rw [finite_gap ha hn hs ht hm hg small]
  exact split_le hl.le (amplitude_le hl h (by omega)) hb hn

end Kasumi.Buried
#print axioms Kasumi.Buried.product_eq_origin
#print axioms Kasumi.Buried.amplitude_le
#print axioms Kasumi.Buried.interior_max
#print axioms Kasumi.Buried.fit_range
