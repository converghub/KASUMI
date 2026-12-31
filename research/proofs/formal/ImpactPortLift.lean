import ImpactPortBook

/-! The five actual heat loads determine all eight coordinates. The inverse needs neither the density, the shear coefficient, the material law, nor the velocity sequence. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

open Coupled
variable {C : ℝ} {d : Balance.Ledger}

def face (m : ℕ) : ℝ := 1/(m:ℝ)^2
def weight (m n : ℕ) : ℝ := face m/n
def space (m : ℕ) (F S : ℝ) := -face m*(F/4+S/28)
def time (h : ℝ) (m n : ℕ) (D F S : ℝ) := speed h n * D + weight m n*(F/4-S/28)

def sectionHeat (d : Balance.Ledger) : Fin 5 → ℝ := ![d.front,d.drag,d.fluid,d.solid,d.slip]

def lift (h : ℝ) (m n j : ℕ) (x : Fin 5 → ℝ) : Fin 8 → ℝ :=
  ![x 0,x 1,x 2,x 3,x 4,space m (x 2) (x 3),
    time h m n (x 1) (x 2) (x 3),damping h n j * x 1]

theorem space_eq (C ν k T : ℝ) (m : ℕ) :
    space m (liquid C ν T) (material C ν k T) = -bias (mesh m C) ν k T := by
  unfold space face liquid material bias mesh
  ring

theorem lag_eq (C ν k : ℝ) (hm : 0 < m) (hn : 0 < n) (hT : grid 0 h n = T) :
    weight m n*(liquid C ν T/4-material C ν k T/28) = lag (mesh m C) k T h := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [←hT,Relax.grid,zero_add,lag,weight,face,mesh,liquid,material]
  field_simp
  ring

theorem assemble {e : Fin 8 → ℝ} (h₀ : e 0 = d.front) (h₁ : e 1 = d.drag)
    (h₂ : e 2 = d.fluid) (h₃ : e 3 = d.solid) (h₄ : e 4 = d.slip)
    (hx : e 5 = space m d.fluid d.solid)
    (hy : e 6 = time h m n d.drag d.fluid d.solid)
    (hz : e 7 = damping h n j * d.drag) :
    e = lift h m n j (sectionHeat d) := by
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact hx
  · exact hy
  exact hz

theorem factorization (hd : Matched d u C ν k T) (hu : 0 < u) (hc : 0 < C)
    (hν : 0 ≤ ν) (hk : 0 ≤ k) (hh : 0 < h) (hm : 0 < m) (hn : 0 < n)
    (hT : grid 0 h n = T) (j : ℕ) :
    run d u (mesh m C) ν k T h n j = lift h m n j (sectionHeat d) := by
  obtain ⟨_,hx,hy,hz,_⟩ := signed hd hu (room hm hc).le hν hk hh hn hT j
  refine assemble rfl rfl rfl rfl rfl ?_ ?_ hz
  · rw [hd.2.2.2.1,hd.2.2.2.2,space_eq]
    exact hx
  rw [time,hd.2.2.2.1,hd.2.2.2.2,lag_eq _ _ _ hm hn hT]
  exact hy

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.space_eq
#print axioms Kasumi.Impact.Port.lag_eq
#print axioms Kasumi.Impact.Port.assemble
#print axioms Kasumi.Impact.Port.factorization
