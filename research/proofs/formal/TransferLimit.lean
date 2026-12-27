import TransferField

/-! A sharp minimax gap and the limiting pressure generate the same field. Centers may differ and degrees may be redundant. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

variable {o e : ℝ}
variable {F : Subfield ℝ}

theorem passing (hn : 2≤N) (hl : a.lo∈F) (hv : Admits a v) (hv' : v∈F) : axis a N v∈F := by
  rw [axis,cutoff_value hn hv]
  exact forward (F.add_mem hl (ofNat_mem F 3))
    (F.div_mem (F.sub_mem hv' hl) (ofNat_mem F 4)) N

theorem relevant (hn : 2≤N) (ho : o≤a.lo) (he : 0≤e)
    (ht : limit a N (power N k o) e<a.hi) : N≤k := by
  by_contra! hh
  have hu := (below (sensor N k ho).toResponse hn he (right a)).mp
    (by rw [formula_any (by omega : 0<N) _ _ (right a),blind hh];positivity)
  exact (not_le.mpr ht) hu

theorem inside (hn : 2≤N) (ho : o≤a.lo) (he : 0≤e)
    (hl : a.lo∈F) (ho' : o∈F) (he' : e∈F)
    (ht : limit a N (power N k o) e<a.hi)
    (hg : axis a N (limit a N (power N k o) e)∈F) : limit a N (power N k o) e∈F := by
  have hp := (sensor N k ho).toResponse
  have hv := (maximum hp hn he).1.1
  rcases hv.1.eq_or_lt with h|h
  · exact h ▸ hl
  have hs := touch hp hn he ht
  rw [formula_any (by omega : 0<N) _ _ hv] at hs
  rw [axis,cutoff_value hn hv] at hg
  have hd := reverse (by omega : 0<N) (relevant hn ho he ht)
    (F.add_mem hl (ofNat_mem F 3)) (floor_pos a)
    (F.sub_mem hl ho') (sub_nonneg.mpr ho) (by linarith only [h]) hg
    (hs.symm ▸ F.mul_mem (ofNat_mem F 2) he')
  have hu := F.add_mem (F.mul_mem (ofNat_mem F 4) hd) hl
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ)≠0),sub_add_cancel] at hu
  exact hu

theorem single_field (hn : 2≤N) (ho : o≤a.lo) (he : 0≤e)
    (hl : a.lo∈F) (hu : a.hi∈F) (ho' : o∈F) (he' : e∈F) :
    axis a N (limit a N (power N k o) e) ∈F ↔ limit a N (power N k o) e∈F := by
  have hv := (maximum (sensor N k ho).toResponse hn he).1.1
  refine ⟨fun h => ?_,passing hn hl hv⟩
  rcases hv.2.eq_or_lt with ht|ht
  · exact ht.symm ▸ hu
  exact inside hn ho he hl ho' he' ht h

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.passing
#print axioms Kasumi.Buried.Moment.Higher.Transfer.relevant
#print axioms Kasumi.Buried.Moment.Higher.Transfer.inside
#print axioms Kasumi.Buried.Moment.Higher.Transfer.single_field
