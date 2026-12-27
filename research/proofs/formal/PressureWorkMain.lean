import PressureWorkEnvelope
import PressureWorkWindow
import PressureWorkBarycenter
import PressureWorkLocal
import PressureWorkGauge
import PressureWorkEdgeCase
import PressureWorkIntegralSolve

/-! End-to-end bound for the frozen discrete pressure stage under the checked real-arithmetic inequalities. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

def optimize (c : Caps) (V : ℝ) (n : ℕ) :=
  rounds c.U c.Y c.C (Real.sqrt c.H) ⟨0,V,1⟩ n

theorem reported {c : Caps} (ok : Feasible c.U c.Y c.C (Real.sqrt c.H))
    {e : ℝ} (he : Real.sqrt c.Y ≤ e) (n : ℕ) :
    let z := optimize c e n
    z.witness ∈ Set.Icc (0:ℝ) 1 ∧
    cheapCap c z.witness ≤ (Real.sqrt c.D+z.hi)/2 ∧
    ∀ b ∈ Set.Icc (0:ℝ) 1,
      (Real.sqrt c.D+z.hi)/2 ≤ cheapCap c b + e/2^n/2 := by
  obtain ⟨⟨_,hl,hm,hb⟩,hw⟩ := interval ok (initial ok he) n
  refine ⟨hm,?_,?_⟩
  · unfold cheapCap optimize
    linarith only [hb]
  intro b hy
  unfold cheapCap optimize
  simp only [sub_zero] at hw
  linarith only [hl b hy,hw]

variable {u f H : Vec E} {p a rho : Vec V} {d : Totals}
  {m M δ : ℝ} {c k : Finset V} (j : V) (hv : Verified g u p f H a d)
  (ht : Tested g u p f rho m M δ c k)

include hv ht
theorem no_reference {e : ℝ}
    (he : Real.sqrt (aggregate g p f H a d).Y ≤ e) (n : ℕ) :
    let caps := aggregate g p f H a d
    let z := optimize caps e n
    let lo := sensor g p f a d rho m M δ j c k
    Solves g u (solution g u p) ∧
      (∀ q, Solves g u q →
        energy g (p-q) ≤ pressureCap caps ∧
        len (R g) (f-corrected g u q) ≤
          min (Real.sqrt (splitCap caps)) ((Real.sqrt caps.D+z.hi)/2) ∧
        WorkBand g u p f (pressureCap caps) d.defect lo q) ∧
      ∀ b ∈ Set.Icc (0:ℝ) 1,
        (Real.sqrt caps.D+z.hi)/2 ≤ cheapCap caps b + e/2^n/2 := by
  obtain ⟨hb,hc,hd⟩ := reported (testable g (aggregate_ok g hv)) he n
  refine ⟨solved g u p,?_,hd⟩
  intro q hq
  obtain ⟨⟨hp,hf⟩,hw⟩ := evidence g j hv ht hq _ hb
  exact ⟨hp,hf.trans (min_le_min le_rfl hc),hw⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.reported
#print axioms Kasumi.PressureWork.no_reference
