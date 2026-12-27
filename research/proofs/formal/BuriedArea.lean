import BuriedPressure
import BuriedTwist

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
open intervalIntegral
open MovingPatch
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D : ℝ) (b : ℝ → ℝ) (y α r : ℝ) (hr : r^2=1)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
variable (i : I)

def face (F : StiffPhase.EOS → (V → ℝ) → ℝ → State V → State V → ℝ) (t : ℝ) :=
  ∑ i, F (g L hL i) (inward r) (wave D r p) (before (t:=t) h D b y α r i)
    (after (t:=t) h D b y α r i)

include hr
theorem shock_area (t : ℝ) :
    face h D b y α r L hL FrontHeat.shockBoth t = 2*rate p := by
  simp only [face,(through h D b y α r hr L hL t).heat]
  norm_num [Fin.sum_univ_three,j]
  ring

theorem rev_area (t : ℝ) :
    face h D b y α r L hL FrontHeat.revBoth t = 2*(p+1)-(∑ i,L i)-2*rate p := by
  simp only [face,(through h D b y α r hr L hL t).work]
  norm_num [Fin.sum_univ_three,j,g]
  ring

omit hr
def volume (t : ℝ) (F : Patch I V A → ℝ → ℝ → ℝ) :=
  (∫ z in (0:ℝ)..core a p t, F (patch D b y (middle h α)) t (r*z)) +
  (∫ z in core a p t..meet a p t, F (patch D b y (inlet h α r)) t (r*z)) +
  (∫ z in meet a p t..outer t, F (patch D b y (buffer a α r)) t (r*z)) +
  (∫ z in outer t..2, F (patch D b y (ambient r)) t (r*z))

include ht
theorem drag_area : volume h D b y α r t MovingPatch.drag = 8 := by
  simp only [volume,generation,middle,inlet,buffer,quiet,ambient,mul_assoc,law_thin ht]
  simp [integral_const,outer]
  linear_combination 8*reciprocal ht.1

theorem expansion_area :
    volume h D b y α r t (MovingPatch.work (g L hL) (frame (planar D))) =
    (∑ i, L i)-4 := by
  simp only [volume,reversible_density,middle,inlet,buffer,quiet,ambient]
  simp [integral_const,Fin.sum_univ_three,j,outer]
  linear_combination (L 0+L 1+L 2-4)*reciprocal ht.1

end Kasumi.Buried
#print axioms Kasumi.Buried.shock_area
#print axioms Kasumi.Buried.rev_area
#print axioms Kasumi.Buried.drag_area
#print axioms Kasumi.Buried.expansion_area
