import BuriedArea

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

def compressionAt (t : ℝ) :=
  face h D b y α r L hL FrontHeat.revBoth t +
    volume h D b y α r t (MovingPatch.work (g L hL) (frame (planar D)))
def frictionAt (t : ℝ) := volume h D b y α r t MovingPatch.drag
def shockAt := face h D b y α r L hL FrontHeat.shockBoth

def whole (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ z in (0:ℝ)..t, u 1 z + u (-1) z

def rev := whole (fun r => compressionAt h D b y α r L hL)
def drag := whole (fun r => frictionAt h D b y α r)
def shock := whole (fun r => shockAt h D b y α r L hL)

theorem whole_const {u : ℝ → ℝ → ℝ} {c : ℝ} (ht : 0 ≤ t)
    (hu : ∀ r, r^2 = 1 → ∀ s ∈ Icc 0 t, u r s = c) : whole u t = 2*c*t := by
  have he : EqOn (fun z => u 1 z + u (-1) z) (fun _ => c+c) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    intro z hz
    exact congrArg₂ (·+·) (hu 1 (by norm_num) z hz) (hu (-1) (by norm_num) z hz)
  rw [whole,integral_congr he,integral_const,smul_eq_mul]
  ring

include ht
theorem shock_total : shock h D b y α L hL t = 4*rate p*t := by
  rw [shock,whole_const (u:=fun r => shockAt h D b y α r L hL) (c:=2*rate p) ht.1 (fun r hr z _ => shock_area h D b y α r hr L hL z)]
  ring

theorem drag_total : drag h D b y α t = 16*t := by
  rw [drag,whole_const (u:=fun r => frictionAt h D b y α r) (c:=8) ht.1
    (fun r _ _ hz => drag_area h ⟨hz.1,hz.2.trans ht.2⟩ D b y α r)]
  ring

theorem rev_total : rev h D b y α L hL t = 4*(p-1-rate p)*t := by
  rw [rev,whole_const (c:=2*(p-1-rate p)) ht.1]
  · ring
  intro r hr z hz
  rw [compressionAt,rev_area h D b y α r hr L hL,
    expansion_area h ⟨hz.1,hz.2.trans ht.2⟩]
  ring

theorem exact_budget :
    ((∑ i, energyStore h D b y α L hL i t)-(∑ i, energyStore h D b y α L hL i 0)) =
      rev h D b y α L hL t+shock h D b y α L hL t+drag h D b y α t := by
  rw [rev_total h ht,shock_total h ht,drag_total h ht,mixture_store,mixture_store]
  unfold lag
  ring

theorem ledger (U E B : ℝ) :
    U - rev h D b y α L hL t = shock h D b y α L hL t+drag h D b y α t+
      spatialDefect h D b y α L hL E t + (B-E) + (U-B) := by
  rw [spatialDefect,exact_budget h ht]
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.whole_const
#print axioms Kasumi.Buried.shock_total
#print axioms Kasumi.Buried.drag_total
#print axioms Kasumi.Buried.rev_total
#print axioms Kasumi.Buried.exact_budget
#print axioms Kasumi.Buried.ledger
