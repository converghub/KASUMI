import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace Kasumi.Release
open Set

def x : ℝ := 0.68
def U : ℝ := 0.54
def P (z : ℝ) := 1/z^2 + 4*z*(1-z^2)
def S (a b : ℝ) := Real.sqrt ((1/(a^2*b)+1/(a*b^2)+4*(a^2+a*b+b^2-1))/2)
def liquid (z : ℝ) := Real.sqrt (1/P z)
def D (z : ℝ) := Real.sqrt ((P z-1)*(1-liquid z)/4)
def mismatch (y z : ℝ) := U+(x-y)*S x y+(y-z)*S y z+D z

theorem start_stretch : x ∈ Ioc (0:ℝ) 1 := by norm_num [x,mem_Ioc]

end Kasumi.Release
end
#print axioms Kasumi.Release.start_stretch
