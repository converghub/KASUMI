import LargeLowerShape

/-! From bounded integer costs and the drift equations to the two wave capacities. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Cert
variable {h w Q S U D J : ℕ} {R T c d : ℝ} {a b : Grid}

structure Receipt (h w Q : ℕ) (g : Grid) (R d : ℝ) where
  S : ℕ
  U : ℕ
  D : ℕ
  B : ℕ → ℕ
  countB : ∀ j ≤ 4, totalCost h w Q S U D g j = B j
  scale : 0<S
  denom : 0<D
  numer : 0<U
  size : 5000 ≤ h*w
  tilt : ∀ j ≤ 4, (B j/S:ℝ) ≤ 30 ∧
    (B j/S:ℝ)/(999/1000)+1/10000 ≤ (U/D:ℝ)*R-d-Phase.gap j

def Receipt.pack (r : Receipt h w Q a R d) (hQ : 0<Q)
    (skew : ∃ σ : Label h w → Label h w, Function.Involutive σ ∧ ∀ i, value Q a (σ i) = -value Q a i) :
    Wave h w R d where
  weight := value Q a
  t := (r.U/r.D:ℝ)
  ok := by
    refine ⟨?_,div_pos (Nat.cast_pos.mpr r.numer) (Nat.cast_pos.mpr r.denom),skew,?_⟩
    · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact r.size
    intro j hj
    have ht := totalCost_le (h:=h) (w:=w) a hQ r.scale r.denom r.U j
    rw [r.countB j hj] at ht
    exact ⟨ht.trans (r.tilt j hj).1,(add_le_add_right
      (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ)≤999/1000)) _).trans (r.tilt j hj).2⟩

variable [NeZero h] [NeZero w]

def assemble (ha : Receipt h w Q a R d) (hb : Receipt h w Q b T d)
    (he : shape h w Q J a b = true) (hj : h*w*J = Q) (hq : 0<Q) :
    Kernel h w R T d where
  H := ha.pack hq ⟨fun i => (i.1,1-i.2),fun i => by simp,fun i => oddH he i.1 i.2⟩
  V := hb.pack hq ⟨fun i => (1-i.1,i.2),fun i => by simp,fun i => oddV he i.1 i.2⟩
  oddH := oddH he
  oddV := oddV he
  div := source he hj hq

end Cert

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Cert.assemble
