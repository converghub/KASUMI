import FanObservation
import BuriedFVTrain

/-! Closed form of a general diagonal quadratic gauge. It contains the separate normal and transverse contributions to unresolved kinetic energy. -/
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
open intervalIntegral
open Buried (Gauge Train testSum measured transform)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

open BuriedFV (quad ConservesAverage)
variable (i : I)

def diagonal (c x X y Y z Z u v : ℝ) : Probe :=
  ⟨quad 0 z Z,quad c x X,y,Y,u,v,by unfold quad;fun_prop,by unfold quad;fun_prop⟩

variable (c x X y Y d Z u v : ℝ)

theorem diagonal_basis :
    basis (diagonal c x X y Y d Z u v) B t =
      quad (y*B+Y*B^2) (d*thin t) (Z*thin t^2) := by
  funext w
  simp only [basis,diagonal,quad]
  ring

include ht
theorem quadratic :
    cell h D B z α t (probe (diagonal c x X y Y d Z u v) i) =
      2*j i*((load a+1)*(quad c x X D+quad 0 y Y B+quad 0 d Z (z*thin t))+
        Z*thin t^2*α^2*load a^3/3+X*(load a+1/3-2*lag a t*(p-1))+Y*(s i)^2*second a p t)+
        u*(4*j i+2*j i*(p+3)*lag a t)+4*span t*v := by
  rw [observe h ht,model,diagonal_basis]
  simp only [diagonal,evenWeight,defect]
  rw [BuriedFV.symmetric_base _ _ _ _ _ _ _ _ _ _ _ _ _ ht.1]
  unfold intercept Buried.curvature quad
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.diagonal_basis
#print axioms Kasumi.Fan.quadratic
