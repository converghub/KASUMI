import medium_ribbon_work
import medium_weighted

/-! Lift the two-coordinate experiment to a continuum of additional modes.
Every original test and every heat channel survive the projection. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : Kernel H}
    (R : Ribbon L)

def tracePort (d : Duo) : Port H where
  μ := Measure.dirac 0
  finite := inferInstance
  K := {0}
  compact := isCompact_singleton
  inside := by simp
  probe := fun _ => carrier R d
  smooth := contDiff_const
  wind := fun _ => 0
  regular := contDiff_const

def traced : System H :=
  ⟨L,lake,tracePort R (vec2 1 2),fun i => tracePort R (channel i),1,by norm_num,baseline L lake⟩

def traceState (y : State H) : State Duo := (R.pick y.1,R.pick y.2.1,y.2.2)

theorem pick_embed (a : Duo) : R.pick (R.embed a) = a := by
  have he (z : ℝ) := R.vertical (R.embed a) (Benchmark.point z 0)
  have h0 := he 0
  have h1 := he 1
  norm_num [R.unit,duo_value,Benchmark.point,profile] at h0 h1
  ext i
  fin_cases i
  · change R.pick (R.embed a) 0 = a 0
    linarith only [h0,h1]
  · change R.pick (R.embed a) 1 = a 1
    linarith only [h0,h1]

variable [CompleteSpace H]

theorem trace_probe (d : Duo) (v : H) :
    ⟪gram L lake (carrier R d),v⟫ = ⟪d,R.pick v⟫ := by
  rw [gram_inner,carrier_test]

theorem trace_changes (v : H) (z : Book) :
    changes (weighted (traced R)) v z =
      changes (twin (physical duo_visible)) (R.pick v) z := by
  simp only [changes,factor,weighted,massPort,traced,tracePort,twin,probe,Port.loss,Port.rev,
    Port.shock,Port.input,trace_probe]

theorem trace_applied (v w : H) (z : Book) :
    ⟪applied (weighted (traced R)) v z,w⟫ =
      ⟪applied (twin (physical duo_visible)) (R.pick v) z,R.pick w⟫ := by
  simp only [applied,factor,weighted,massPort,traced,tracePort,twin,probe,Port.load,Port.drag,
    integral_dirac,inner_sub_left,real_inner_smul_left,sum_inner,trace_probe]

theorem trace_balance (u v a : H) (z : Book)
    (ha : ∀ w, ordinary L lake a w + work L lake u w =
      ⟪applied (weighted (traced R)) v z,w⟫) (d : Duo) :
    bilinear (physical duo_visible) (R.pick a) d + work duoKernel lake (R.pick u) d =
      ⟪applied (twin (physical duo_visible)) (R.pick v) z,d⟫ := by
  have h := ha (R.embed d)
  rw [ordinary_swap,ribbon_mass,ordinary_swap,ordinary_integral,ribbon_work R,trace_applied,
    pick_embed] at h
  rw [physical_mass,duo_work]
  exact h

theorem trace_accel (u v a : H) (z : Book)
    (ha : ∀ w, ordinary L lake a w + work L lake u w =
      ⟪applied (weighted (traced R)) v z,w⟫) : a = R.embed (R.pick a) := by
  apply gram_inj L lake R.visible
  apply ext_inner_right ℝ
  intro w
  have h := trace_balance R u v a z ha (R.pick w)
  rw [physical_mass,duo_work] at h
  have he := ha w
  rw [ribbon_work R,trace_applied] at he
  rw [gram_inner,gram_inner,ribbon_mass,ordinary_integral duoKernel]
  exact add_right_cancel (he.trans h.symm)

variable {q v : H} {T : ℝ} {x : ℝ → State H}

theorem trace_motion (hx : OrdinaryMotion (weighted (traced R)) q v T x) :
    Weak (twin (physical duo_visible)) (R.pick q) (R.pick v) T (fun s => traceState R (x s)) := by
  refine ⟨by dsimp only; rw [hx.1]; rfl,fun s hs => ?_⟩
  obtain ⟨_,hq,⟨a,hv,ha⟩,hz⟩ := hx.2 s hs
  refine ⟨?_,R.pick.hasFDerivAt.comp_hasDerivAt s hq,⟨R.pick a,
    R.pick.hasFDerivAt.comp_hasDerivAt s hv,trace_balance R _ _ a _ ha⟩,?_⟩
  · intro p _
    change 0 < vol duoKernel (R.pick (x s).1) p
    rw [triangular_volume _ duo_triangular]
    exact one_pos
  · rw [trace_changes] at hz
    exact hz

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.pick_embed
#print axioms Kasumi.FreeBoundary.Medium.trace_probe
#print axioms Kasumi.FreeBoundary.Medium.trace_changes
#print axioms Kasumi.FreeBoundary.Medium.trace_applied
#print axioms Kasumi.FreeBoundary.Medium.trace_balance
#print axioms Kasumi.FreeBoundary.Medium.trace_accel
#print axioms Kasumi.FreeBoundary.Medium.trace_motion
