import BuriedUnchanged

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

def pressureGauge (i : I) (P : ℝ → ℝ) : Gauge := fun Q => P (Q i).p

theorem pressure_read (P : ℝ → ℝ) (t : ℝ) :
    cell h D b y α t (pressureGauge i P) =
      4*P (j i)+2*(P (j i*p)-P (j i))*core a p t := by
  simp [cell,innerHalf,edgeHalf,sectionOf,pressureGauge,value,state,middle,inlet,buffer,
    ambient,quiet,integral_const]
  ring

def energyStore (t : ℝ) :=
  cell h D b y α t (fun Q => FrontHeat.U (g L hL i) (Q i))

theorem stored (t : ℝ) :
    energyStore h D b y α L hL i t = 4*(j i+L i)+2*j i*(p+3)*lag a t := by
  have hc : (fun Q : I → State V => FrontHeat.U (g L hL i) (Q i)) =
      pressureGauge i (fun x => x+L i) := by
    funext Q
    norm_num [FrontHeat.U,g,pressureGauge]
  rw [energyStore,hc,pressure_read]
  linear_combination 2*j i*(inside h t).2

theorem change (t : ℝ) :
    HasDerivAt (energyStore h D b y α L hL i) (j i*(p+3)) t := by
  rw [show energyStore h D b y α L hL i = _ from funext (stored h D b y α L hL i)]
  convert ((((hasDerivAt_id' t).div_const (2:ℝ)).const_add (window a)).const_mul
    (2*j i*(p+3))).const_add (4*(j i+L i)) using 1
  ring

theorem mixture_store (t : ℝ) :
    (∑ i, energyStore h D b y α L hL i t) =
      16+4*(∑ i, L i)+8*(p+3)*lag a t := by
  simp [stored,Fin.sum_univ_three,j]
  ring

def spatialDefect (U : ℝ) (t : ℝ) :=
  U - ((∑ i, energyStore h D b y α L hL i t)-(∑ i, energyStore h D b y α L hL i 0))

theorem spatial_difference {q : ℝ} (k : Admits a q) (U t : ℝ) :
    spatialDefect h D b y α L hL U t-spatialDefect k D b y α L hL U t = 4*(q-p)*t := by
  simp only [spatialDefect,mixture_store,lag]
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.pressure_read
#print axioms Kasumi.Buried.stored
#print axioms Kasumi.Buried.change
#print axioms Kasumi.Buried.mixture_store
#print axioms Kasumi.Buried.spatial_difference
