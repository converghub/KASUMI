import TransferShift

/-! The extremizing pair consumes exactly the available error on every limiting unsaturated channel. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

variable {o e : ℝ}

theorem touch (h : Response a N D) (hn : 2≤N) (he : 0≤e)
    (hl : limit a N D e<a.hi) :
    arc a N D (limit a N D e)=2*e := by
  have hu := (not_iff_not.mpr (below h hn he (right a))).mpr (not_le.mpr hl)
  obtain ⟨v,hv,hh⟩ := intermediate_value_Icc a.valid (curve_cont h)
    (show 2*e∈Icc (arc a N D a.lo) (arc a N D a.hi) from
      ⟨by rw [bare hn];positivity,(lt_of_not_ge hu).le⟩)
  have hm := (maximum h hn he).1
  exact hm.2.antisymm (hh.symm.trans_le
    (segment h hn hv hm.1 ((below h hn he hv).mp hh.le)))

theorem stronger (hn : 0<N) (hk : N≤k) (hx : 0≤x) :
    StrictMonoOn (sense N k x) (Ici 0) := by
  intro y hy z _ hz
  refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hy hz.le _) (gain_nonneg N k j hx)) ?_
  refine ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self _),?_⟩
  rw [top]
  have hq : (0:ℝ)<coefficient N k := by exact_mod_cast positive_coefficient hn hk
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hz hy (by omega)) hq

theorem power_strict (hn : 0<N) (hk : N≤k) (ho : o≤a.lo) :
    StrictMonoOn (arc a N (power N k o)) (Icc a.lo a.hi) := by
  intro v hv w hw hh
  rw [formula_any hn _ _ (a:=a) hv,formula_any hn _ _ (a:=a) hw]
  exact stronger hn hk (sub_nonneg.mpr ho)
    (mem_Ici.mpr (by linarith only [hv.1])) (mem_Ici.mpr (by linarith only [hw.1]))
    (by linarith only [hh])

theorem strict_cut (hn : 2≤N) (hk : N≤k) (ho : o≤a.lo) (he : 0≤e)
    (hv : Admits a v) (ht : v<a.hi) :
    v<limit a N (power N k o) e ↔ arc a N (power N k o) v<2*e := by
  have hp := (sensor N k ho).toResponse
  have hm := (maximum hp hn he).1
  constructor
  · exact fun h => (power_strict (by omega : 0<N) hk ho hv hm.1 h).trans_le hm.2
  intro h
  apply lt_of_le_of_ne ((below hp hn he hv).mp h.le)
  intro heq
  exact h.ne (heq.symm ▸ touch hp hn he (heq.symm.trans_lt ht))

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.touch
#print axioms Kasumi.Buried.Moment.Higher.Transfer.stronger
#print axioms Kasumi.Buried.Moment.Higher.Transfer.power_strict
#print axioms Kasumi.Buried.Moment.Higher.Transfer.strict_cut
