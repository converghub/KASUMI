import ImpactTwin

/-! One physical box for any synchronized time interval. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled

variable {S T : Stack}

namespace Common

theorem windows (p : Common S T) {start finish : ℝ} (hs : start < 0)
    (he : S.arrive < finish) (hk : S.Safe finish) :
    ∃ u : Window S, ∃ v : Window T, Shared u v ∧ u.start = start ∧ u.finish = finish ∧
      u.left < S.gas.s * start ∧ v.left < T.gas.s * start ∧
      S.depth + S.solid.c * (finish - S.arrive) < u.right ∧
      T.depth + T.solid.c * (finish - T.arrive) < v.right := by
  let x := enclosure S hs he hk 0 le_rfl
  let y := enclosure T hs (p.time.symm.trans_lt he) ((p.safe _).mp hk) 0 le_rfl
  obtain ⟨l,hl⟩ := exists_lt (min x.left y.left)
  obtain ⟨r,hr⟩ := exists_gt (max x.right y.right)
  have lx : l < x.left := hl.trans_le (min_le_left _ _)
  have ly : l < y.left := hl.trans_le (min_le_right _ _)
  have rx : x.right < r := (le_max_left _ _).trans_lt hr
  have ry : y.right < r := (le_max_right _ _).trans_lt hr
  have il : l < S.gas.s * start := lx.trans_le x.initial
  have jl : l < T.gas.s * start := ly.trans_le y.initial
  have ir : S.depth + S.solid.c * (finish - S.arrive) < r := x.final.trans_lt rx
  have jr : T.depth + T.solid.c * (finish - T.arrive) < r := y.final.trans_lt ry
  exact ⟨⟨start,finish,l,r,hs,he,hk,il.le,fun h => lx.le.trans (x.reflection h),ir.le⟩,
    ⟨start,finish,l,r,hs,p.time.symm.trans_lt he,(p.safe _).mp hk,jl.le,
      fun h => ly.le.trans (y.reflection h),jr.le⟩,
    ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,il,jl,ir,jr⟩

end Common

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.Common.windows
