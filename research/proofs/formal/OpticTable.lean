import OpticMarch

/-! All coefficients up to order k are recovered together by a single reflected walk. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open PressureScan

def table (N : ℕ) : ℕ → Held (Walk N) × List ℕ
  | 0 =>
    let W := cache (beginWalk N)
    (W,[W.get (Fin.last N)])
  | k+1 =>
    let (A,v) := table N k
    let W := cache (advance A.get)
    (W,W.get (Fin.last N)::v)

theorem tabulates (hn : 0<N) (k : ℕ) :
    Located N k (table N k).1.get ∧
    (table N k).2.reverse=(List.range (k+1)).map (coefficient N) := by
  induction k with
  | zero =>
    have h := zero N
    simp only [table,cache_eq,h,measured h,List.reverse_singleton,show List.range (0+1)=[0] from rfl,List.map_cons,
      List.map_nil,and_self]
  | succ k ih =>
    have hh := advance_correct hn ih.1
    simp only [table,cache_eq,List.reverse_cons,ih.2,measured hh]
    exact ⟨hh,by rw [show List.range (k+1+1)=List.range (k+1)++[k+1] from List.range_succ,List.map_append];rfl⟩

def aliases (N k : ℕ) : Held (ℕ → ℕ) :=
  let T := (table N k).2.reverse.toArray
  ⟨fun j => if h : j<T.size then T[j] else coefficient N j,k+1⟩

theorem aliases_eq (hn : 0<N) (k : ℕ) : (aliases N k).get=coefficient N := by
  funext j
  rw [aliases]
  simp [(tabulates hn k).2]

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.tabulates
#print axioms Kasumi.Buried.Moment.Higher.Optic.aliases_eq
