import Pressure
import Transfer
import Recovery

/-! Value of an arbitrary linear goal, also used with a pressure adjoint. -/
noncomputable section
namespace Kasumi
open OrderLaw.Oracle (value Reads)
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def labels (w : V → ℝ) := Finset.univ.image w
def edit (w u : V → ℝ) := Finset.univ.filter (fun i => w i ≠ u i)

def variation (G : Net V E) (u : V → ℝ) : ℝ :=
  ∑ e, G.cap e * |u (G.src e) - u (G.dst e)|

def objective (G : Net V E) (w u err : V → ℝ) : ℝ :=
  variation G u + ∑ i, err i * |w i - u i|

def GoalCan (G : Net V E) (w err : V → ℝ) (k : ℕ) (D : ℝ) : Prop :=
  ∃ alg : (V → ℝ) → ℝ, Reads k alg ∧
    ∀ f z, Report G err f z → |value w (div G f) - alg z| ≤ D

def Tight (G : Net V E) (w u err : V → ℝ) (f : E → ℝ) : Prop :=
  (∀ e, u (G.dst e) < u (G.src e) → f e = G.cap e) ∧
  (∀ e, u (G.src e) < u (G.dst e) → f e = -G.cap e) ∧
  (∀ i, u i < w i → div G f i = err i) ∧
  (∀ i, w i < u i → div G f i = -err i)

end Kasumi
