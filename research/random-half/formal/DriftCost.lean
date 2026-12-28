import DriftInlet
import DriftOcean
import DeepFloorPremium

noncomputable section
namespace Kasumi.Grid.Deep.Tide.Profile
open Finset Real Large Extra


open Extra.Multi Large.Cert

/-- 35 clears both routing charges, 5 and 7. -/
def denBill : ℕ := 35*unit

def rowFee (x : ℕ) : ℕ :=
  14326409542860800 + 10240 * (5*subtotal Inlet.rays 5 x + 7*subtotal Ocean.rays 5 x)

def rate (x : ℕ) : ℝ := rowFee x / (denBill:ℝ)

def cost (a b c x : ℕ) : ℕ :=
  a + b*rowFee x + c*rowFee x*delta x 43

def charge (f : ℕ → ℕ) : Book → ℕ
  | [] => 0
  | i::s => f i.x * i.w + charge f s

def verify (n q k j d : ℕ) (f : ℕ → ℕ) (u z : ℕ) (s : Book) (t : ℕ → ℕ) :=
  decide (charge f (seed n q s) < u*Multi.bill n q k j d s t + z*Spread.bill n q k j d s t)

end Kasumi.Grid.Deep.Tide.Profile
