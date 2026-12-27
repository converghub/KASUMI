import PressureWorkFluxDirect
import PressureWorkUniversal

/-! Bounds on pressure and both face estimates, with individually selectable coefficients. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

structure Caps where
  D : ℝ
  H : ℝ
  T : ℝ
  U : ℝ
  Y : ℝ
  C : ℝ

def pressureChoice (c : Caps) := best c.U c.Y c.C
def pressureCap (c : Caps) := parabola c.U c.Y c.C (pressureChoice c)
def splitChoice (c : Caps) := best (c.D+c.H+c.T/2) ((c.D+c.Y)/2) (c.H+max 0 (c.C-c.H)/2)
def splitCap (c : Caps) :=
  parabola (c.D+c.H+c.T/2) ((c.D+c.Y)/2) (c.H+max 0 (c.C-c.H)/2) (splitChoice c)
def cheapCap (c : Caps) (b : ℝ) :=
  (Real.sqrt c.D+shape c.U c.Y c.C (Real.sqrt c.H) b)/2

structure Certified (f h : Vec E) (t : Vec V) (c : Caps) : Prop where
  valid : Valid g p f h t
  absorbable : CanAbsorb g (B g h)
  d : sqN (R g) (defect g u p f) ≤ c.D
  face : sqN (R g) h ≤ c.H
  cell : sqN g.s t ≤ c.T
  base : cost g u p f h t ≤ c.U
  other : cost g u p f 0 (shift g t h 1) ≤ c.Y
  distance : c.C ≤ sqN (R g) h + ∑ i, (B g h i)^2/g.s i

variable {u p} {f h : Vec E} {t q : Vec V} {c : Caps} (hcert : Certified g u p f h t c)
  (hq : Solves g u q)

include hcert

theorem certified_mix (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    cost g u p f (route h b) (shift g t h b) ≤ parabola c.U c.Y c.C b := by
  rw [cost_eq,correction_mix]
  exact blend_cost g (by rw [←cost_eq]; exact hcert.base)
    (by rw [←cost_eq]; exact hcert.other)
    (by rw [separation g hcert.absorbable]; exact hcert.distance) hb

theorem testable : Feasible c.U c.Y c.C (Real.sqrt c.H) := by
  refine ⟨Real.sqrt_nonneg _,fun b hb => ?_⟩
  have he := certified_mix g hcert b hb
  rw [cost_eq] at he
  exact (positive g _).trans he

include hq
theorem estimates (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    energy g (p-q) ≤ pressureCap c ∧
    len (R g) (f-corrected g u q) ≤ min (Real.sqrt (splitCap c)) (cheapCap c b) := by
  have hz := hcert.absorbable
  have he := hcert.valid
  refine ⟨(bounds_both g (routable g hz (pressureChoice c) he) hq).1.trans
    (certified_mix g hcert _ (best_mem ..)),le_min ?_ ?_⟩
  · apply Real.sqrt_le_sqrt
    have hy := hcert.other
    rw [cost,sub_zero] at hy
    exact direct_blend g he hq hcert.d hcert.face hcert.cell hy hcert.distance hz
      (best_mem ..)
  have hh := route_flux g he hq hz hcert.base hcert.other hcert.distance
    (len_cap _ hcert.d) (len_cap _ hcert.face) hb
  rw [cheapCap]
  linarith only [hh]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.certified_mix
#print axioms Kasumi.PressureWork.testable
#print axioms Kasumi.PressureWork.estimates
