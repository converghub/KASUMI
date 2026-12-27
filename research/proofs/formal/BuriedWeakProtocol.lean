import BuriedWeakFinite

/-! A deterministic protocol may choose any tile and any Boolean function of its strength at each node. Both the tile and the function may depend on the entire preceding transcript. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
abbrev Profile (m : ℕ) := Fin m → ℝ

inductive LocalBits {m : ℕ} : ℕ → (Profile m → Prediction) → Prop
  | done (v : Prediction) : LocalBits 0 (fun _ => v)
  | ask {s : ℕ} (k : Fin m) (test : ℝ → Bool) (f : Bool → Profile m → Prediction)
      (h : ∀ b, LocalBits s (f b)) : LocalBits (s+1) (fun p => f (test (p k)) p)

variable {m : ℕ}

theorem read_at (k : Fin m) (n : ℕ) (code : ℝ → Bits n)
    {s : ℕ} (f : Bits n → Profile m → Prediction) (h : ∀ b, LocalBits s (f b)) :
    LocalBits (s+n) (fun p => f (code (p k)) p) := by
  induction n with
  | zero =>
    have he (p : Profile m) : code (p k) = Fin.elim0 := by
      funext j
      exact Fin.elim0 j
    simp only [he,Nat.add_zero]
    exact h _
  | succ n ih =>
    let g := fun b (v : Bits n) => f (Fin.cons (α:=fun _ => Bool) b v)
    have ht (b : Bool) := ih (fun x => Fin.tail (code x)) (g b) (fun _ => h _)
    have hh := LocalBits.ask k (fun x => code x 0)
      (fun b p => g b (Fin.tail (code (p k))) p) ht
    simpa only [g,Fin.cons_self_tail] using hh

abbrev Words (d : Fin m → ℕ) := (k : Fin m) → Bits (d k)

theorem read_parallel (d : Fin m → ℕ) (code : ∀ k, ℝ → Bits (d k))
    (f : Words d → Prediction) :
    LocalBits (∑ k, d k) (fun p => f (fun k => code k (p k))) := by
  suffices ∀ (s : Finset (Fin m)) (base : Words d),
      LocalBits (∑ k ∈ s, d k) (fun p => f (fun k => if k ∈ s then code k (p k) else base k)) by
    simpa only [Finset.mem_univ,if_true] using this Finset.univ (fun _ _ => false)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro base
    simp
    exact LocalBits.done _
  | @insert k s hk ih =>
    intro base
    rw [Finset.sum_insert hk,add_comm]
    let g := fun (b : Bits (d k)) (p : Profile m) =>
      f (fun j => if j ∈ s then code j (p j) else Function.update base k b j)
    have hh := read_at k (d k) (code k) g (fun b => ih (Function.update base k b))
    convert hh using 1
    funext p
    congr 1
    funext j
    by_cases h : j=k
    · subst j
      simp [hk]
    simp [h]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.read_at
#print axioms Kasumi.BuriedWeak.read_parallel
