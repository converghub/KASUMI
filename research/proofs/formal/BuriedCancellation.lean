import BuriedCoordinates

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
variable (F G P : ℝ → ℝ) (hf : Continuous F)

def halfBase (a : Range) (t : ℝ) :=
  j i * transverseMass F α r (b y) 0 (load a) + G (D-r)*j i*load a + P (j i)*outer t

def base (a : Range) (t : ℝ) :=
  halfBase D b y α 1 i F G P a t + halfBase D b y α (-1) i F G P a t +
  (edgeHalf D b y 1 t (sensor i F G P) + edgeHalf D b y (-1) t (sensor i F G P))

def curvature (G : ℝ → ℝ) (D : ℝ) := G (D+1)+G (D-1)-2*G D

include hf
theorem transverse_merge (l m n u : ℝ) :
    transverseMass F α r (b y) l m + transverseMass F α r (b y) m n +
      transverseMass F α r (b y) n u = transverseMass F α r (b y) l u := by
  have hc : Continuous (transversal F α r (b y)) :=
    hf.comp (continuous_const.add (continuous_const.mul continuous_id'))
  unfold transverseMass
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

theorem compressed_half (t : ℝ) :
    innerHalf h D b y α r t (sensor i F G P) =
      halfBase D b y α r i F G P a t + j i*(G D-G (D-r))*leftMass a p t +
        (P (j i*p)-P (j i))*core a p t := by
  rw [innerHalf,measure_core h D b y α r i F G P hf,measure_inlet h D b y α r i F G P hf,
    measure_guard h D b y α r i F G P hf,halfBase,leftMass]
  linear_combination j i*transverse_merge b y α r F hf 0 (compressed p*core a p t) (rightMass a p t) (load a)
    + G (D-r)*j i*junction h t

theorem observe (t : ℝ) :
    cell h D b y α t (sensor i F G P) =
      base D b y α i F G P a t - 2*lag a t*(p-1)*j i*curvature G D +
        2*(P (j i*p)-P (j i))*core a p t := by
  rw [cell,compressed_half h D b y α 1 i F G P hf,compressed_half h D b y α (-1) i F G P hf,
    base,curvature,leftMass,(inside h t).1,sub_neg_eq_add]
  ring

omit hf in
include h in
theorem linear_pressure (t : ℝ) {w : ℝ} (hp : ∀ x, P x = w*x+P 0) :
    2*(P (j i*p)-P (j i))*core a p t = 2*w*j i*(p+3)*lag a t := by
  rw [hp (j i*p),hp (j i)]
  linear_combination 2*w*j i*(inside h t).2

end Kasumi.Buried
#print axioms Kasumi.Buried.transverse_merge
#print axioms Kasumi.Buried.compressed_half
#print axioms Kasumi.Buried.observe
#print axioms Kasumi.Buried.linear_pressure
