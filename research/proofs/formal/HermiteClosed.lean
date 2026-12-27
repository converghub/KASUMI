import HermiteThermal

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
open Set
variable {a : Range} {N : ℕ} {s ε : ℝ} {R : ℕ → ℝ} {v : ℕ → ℝ}
  {x y c d r : ℝ}

theorem mix_nonneg (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : r ∈ Icc (0:ℝ) 1) :
    0 ≤ mix r c d := add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) hc) (mul_nonneg hr.1 hd)

theorem positive_mix (hc : Positive N (put N v c) x y) (hd : Positive N (put N v d) x y)
    (hr : r ∈ Icc (0:ℝ) 1) : Positive N (put N v (mix r c d)) x y := by
  apply (psd_iff ..).mpr
  intro u
  rw [pencil]
  exact mix_nonneg ((psd_iff ..).mp hc u) ((psd_iff ..).mp hd u) hr

theorem feasible_mix (hc : Feasible a N (put N v c)) (hd : Feasible a N (put N v d))
    (hr : r ∈ Icc (0:ℝ) 1) : Feasible a N (put N v (mix r c d)) :=
  ⟨positive_mix hc.real hd.real hr, positive_mix hc.low hd.low hr,
    positive_mix hc.high hd.high hr⟩

theorem closed_positive : IsClosed {c : ℝ | Positive N (put N v c) x y} := by
  have he : {c : ℝ | Positive N (put N v c) x y} =
      ⋂ u : ℕ → ℝ, {c : ℝ | 0 ≤ mix c (Test N (put N v 0) x y u) (Test N (put N v 1) x y u)} := by
    ext c
    simp only [mem_setOf_eq,mem_iInter,psd_iff]
    exact forall_congr' fun u => by rw [pencil_endpoints]
  rw [he]
  refine isClosed_iInter fun _ => isClosed_le continuous_const ?_
  unfold mix
  fun_prop

theorem closed_feasible : IsClosed {c : ℝ | Feasible a N (put N v c)} := by
  have he : {c : ℝ | Feasible a N (put N v c)} =
      {c : ℝ | Positive N (put N v c) 1 0} ∩
      ({c : ℝ | Positive N (put N v c) (a.hi+3) 1} ∩
       {c : ℝ | Positive N (put N v c) (-(a.lo+3)) (-1)}) := by
    ext c
    exact ⟨fun h => ⟨h.real,h.low,h.high⟩,fun ⟨p,q,r⟩ => ⟨p,q,r⟩⟩
  rw [he]
  exact closed_positive.inter (closed_positive.inter closed_positive)

theorem compact_slice : IsCompact {c : ℝ | Slice a N s ε R c} := by
  have hj : IsClosed {c : ℝ | slope a N s *|c-computed a N s R N| ≤ ε} :=
    isClosed_le (by fun_prop) continuous_const
  exact isCompact_Icc.inter_right (hj.inter closed_feasible)

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.mix_nonneg
#print axioms Kasumi.Buried.Hermite.positive_mix
#print axioms Kasumi.Buried.Hermite.feasible_mix
#print axioms Kasumi.Buried.Hermite.closed_positive
#print axioms Kasumi.Buried.Hermite.closed_feasible
#print axioms Kasumi.Buried.Hermite.compact_slice
