import MomentBound

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem compress_limit (h : Profile a N D) (hn : 0<N) (hx : Admits a x) :
    Tendsto (fun q => compress a D q 0 x) (𝓝[>] 0) (𝓝 (D 0 x)) := by
  have hu : Tendsto (fun q => pull a q x) (𝓝[>] 0) (𝓝[Icc a.lo a.hi] x) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous (fun q => pull a q x) := by unfold pull; fun_prop
      have he := hc.continuousWithinAt (s:=Ioi 0) (x:=0)
      simpa [ContinuousWithinAt,pull] using he
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with q hq
    exact pulls hq hx
  simpa only [Function.comp_def,compress,pow_zero,one_mul] using (h.cont 0 hn x hx).tendsto.comp hu

theorem sum_limit (h : Profile a N D) (hn : 0<N) (xs : List ℝ)
    (hx : ∀ p ∈ xs, Admits a p) :
    Tendsto (fun q => testSum xs (compress a D q 0)) (𝓝[>] 0) (𝓝 (testSum xs (D 0))) := by
  induction xs with
  | nil => simp only [testSum,List.map_nil,List.sum_nil]; exact tendsto_const_nhds
  | cons p xs ih =>
    exact (compress_limit h hn (hx p List.mem_cons_self)).add
      (ih fun z hz => hx z (List.mem_cons_of_mem _ hz))

theorem diff_limit (h : Profile a N D) (hn : 0<N) (hl : a.lo ≤ b.lo) (hh : b.hi ≤ a.hi)
    (U V : Train b) :
    Tendsto (fun q => diff (compress a D q) U V) (𝓝[>] 0) (𝓝 (diff D U V)) :=
  (sum_limit h hn U.points (rebase U a hl hh).valid).sub
    (sum_limit h hn V.points (rebase V a hl hh).valid)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.compress_limit
#print axioms Kasumi.Buried.Moment.sum_limit
#print axioms Kasumi.Buried.Moment.diff_limit
