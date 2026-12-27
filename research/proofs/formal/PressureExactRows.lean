import PressureExactInput

/-! Each row may use any finite edge list containing its incidence support. The array implementation precomputes adjacency once, retaining loops and parallel edges. -/
namespace Kasumi.PressureExact
open Finset PressureWork
variable {V E : Type*}

structure Engine (a : Data V E) where
  cache : Cache V
  rows : V → Finset E
  cover : ∀ i e, a.dst e=i ∨ a.src e=i → e ∈ rows i

def dense [Fintype E] (a : Data V E) : Engine a :=
  ⟨direct _,fun _ => univ,fun _ e _ => mem_univ e⟩

def sparse {n : ℕ} [Fintype E] (a : Data (Fin n) E) : Engine a :=
  let lists := Array.ofFn (fun i => univ.filter (fun e => a.dst e=i ∨ a.src e=i))
  ⟨tabulate n,fun i => lists[i.val]'(by
    unfold lists
    rw [Array.size_ofFn]
    exact i.isLt),fun i e h => by simp [lists,h]⟩

variable [DecidableEq V] {a : Data V E} (c : Engine a)

def incidence (a : Data V E) (e : E) (i : V) : ℚ :=
  (if a.dst e=i then 1 else 0) - (if a.src e=i then 1 else 0)

def netQ (f : QVec E) : QVec V := fun i => ∑ e ∈ c.rows i, incidence a e i * f e

def action (s z : QVec V) : QVec V := fun i =>
  netQ c (fun e => a.w e*(z (a.dst e)-z (a.src e))) i + s i*z i

variable [Fintype E] {s : QVec V} {g : Mesh V E} (hm : Matches a s g)
include hm

omit [Fintype E] in
theorem degree_embed (e : E) (i : V) : (incidence a e i : ℝ) = degreeWeight g e i := by
  unfold incidence degreeWeight
  rw [hm.src,hm.dst]
  by_cases hd : a.dst e=i <;> by_cases hs : a.src e=i <;> simp [hd,hs]

theorem net_embed (f : QVec E) : embed (netQ c f) = B g (embed f) := by
  funext i
  rw [embed_at,netQ,net,Rat.cast_sum]
  simp only [Rat.cast_mul,degree_embed hm,embed_at]
  apply sum_subset (subset_univ _)
  intro e _ hn
  have hs := mt (c.cover i e) hn
  simp only [not_or] at hs
  simp [degreeWeight,hm.src,hm.dst,hs.1,hs.2]

theorem action_embed : Represents (action c s) (A g) := by
  intro z
  have hj : embed (fun e => a.w e*(z (a.dst e)-z (a.src e)))=J g (embed z) := by
    funext e
    rw [mem_J,grad,hm.src,hm.dst,hm.w]
    simp [embed]
  funext i
  rw [embed_at,action,Rat.cast_add,Rat.cast_mul,←embed_at (netQ c _),net_embed c hm,hj,
    applyA,Pi.add_apply,mem_S,hm.coeff]
  rfl

variable [Fintype V]

theorem solve_embed :
    embed (solveQ c.cache (action c s) (netQ c a.u))=solution g (embed a.u) 0 := by
  rw [solve_real _ _ _ (action_embed c hm),net_embed c hm]
  rfl

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.degree_embed
#print axioms Kasumi.PressureExact.net_embed
#print axioms Kasumi.PressureExact.action_embed
#print axioms Kasumi.PressureExact.solve_embed
