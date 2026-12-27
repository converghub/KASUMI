import FanGrid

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

open Buried (Train testSum)
open BuriedWeak (times Index site finish boundary ok)
open BuriedFV (lower_admits upper_admits)
variable {a : Range} {p q x t : ℝ} (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q)
  (ht : t ∈ times a)

variable {η y : ℝ} (he : 0 ≤ η)

open BuriedFV (Components Within closeSum)
variable {N : ℕ} (T : Train a) (Y : ℕ → ℝ)
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (σ : Policy)
variable {u : ℝ} {H : List ℝ} (hs : Schedule a 0 H)

def readingsOK (a : Range) (N : ℕ) (η : ℝ) (Y : ℕ → ℝ) :=
  ∀ k : Fin N, feasibleU a η (Y k.val)

theorem realize_levels (p : ℕ → ℝ)
    (hv : ∀ k : Fin N, fitsU a η (Y k.val) (p k.val)) :
    ∃ T : Train a, T.points.length=N ∧ levelsFit a T η Y ∧
      Buried.powers T.points 1=∑ k : Fin N, p k.val := by
  let T : Train a :=
    { points := List.ofFn (fun k : Fin N => p k.val)
      valid := by
        intro x hx
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hx
        exact (hv k).1 }
  have hn : T.points.length=N := List.length_ofFn
  have hg (k : Index T) : T.points.get k=p k.val := by
    simp [T,List.get_eq_getElem]
  refine ⟨T,hn,?_,?_⟩
  · intro k
    rw [hg]
    exact hv ⟨k.val,k.isLt.trans_eq hn⟩
  simp only [Buried.powers,pow_one,Buried.testSum,T,List.map_ofFn,Function.comp_def,List.sum_ofFn]

include he
theorem realizable_iff :
    (∃ T : Train a, T.points.length=N ∧ levelsFit a T η Y) ↔ readingsOK a N η Y := by
  constructor
  · rintro ⟨T,rfl,h⟩ k
    exact (necessaryU (h k)).1
  intro hh
  obtain ⟨T,h₁,h₂,_⟩ := realize_levels Y (N:=N) (fun k => lowU a η (Y k))
    (fun k => sufficientU (hh k) (left_mem_Icc.mpr (interval_order he a _)))
  exact ⟨T,h₁,h₂⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.realize_levels
#print axioms Kasumi.Fan.realizable_iff
