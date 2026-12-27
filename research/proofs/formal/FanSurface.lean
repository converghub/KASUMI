import FanAmplify

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

open Buried (inward wave)
def face (F : StiffPhase.EOS → (V → ℝ) → ℝ → State V → State V → ℝ) (t : ℝ) :=
  span t*∑ i, F (g L hL i) (inward r) (wave D r p) (before (t:=t) h D B z α r i)
    (after (t:=t) h D B z α r i)

include hr
theorem shock_area (ht : 0 ≤ t) :
    face h D B z α r L hL FrontHeat.shockBoth t=2*rate p := by
  simp only [face,(through h D B z α r hr L hL t).heat]
  norm_num [Fin.sum_univ_three,j]
  linear_combination 2*rate p*span_reciprocal ht

theorem rev_area (ht : 0 ≤ t) :
    face h D B z α r L hL FrontHeat.revBoth t =
      2*(p+1)-span t*(∑ i,L i)-2*rate p := by
  simp only [face,(through h D B z α r hr L hL t).work]
  norm_num [Fin.sum_univ_three,j,g]
  linear_combination (2*(p+1)-2*rate p)*span_reciprocal ht

end Kasumi.Fan
#print axioms Kasumi.Fan.shock_area
#print axioms Kasumi.Fan.rev_area
