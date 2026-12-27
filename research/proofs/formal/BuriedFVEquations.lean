import BuriedFVFaces

/-! Finite-volume equations with the face-divergence terms explicit. The last row e is the evaluation state, equal to r for backward Euler and q for forward Euler. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def momentum (q : Cell) (i : I) (k : V) := (q i).ρ*(q i).v k
def totalE (q : Cell) (i : I) := FrontHeat.E (g L hL i) (q i)

structure SolveAt (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (q : ℝ → Cell) (t : ℝ) : Prop where
  mass : ∀ i, HasDerivAt (fun s => (q s i).ρ) 0 t
  mom : ∀ i k, HasDerivAt (fun s => momentum (q s) i k) (push (q t) i k) t
  energy : ∀ i, HasDerivAt (fun s => totalE L hL (q s) i) (power L hL (q t) i) t

structure Evolution (D : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (q : ℝ → Row) (t : ℝ) : Prop where
  faces : Contacts D L hL (q t)
  mass : ∀ B l u w i, HasDerivAt (fun s => (q s B i).ρ)
    (-div D (q t) B l u w (fm i)) t
  mom : ∀ B l u w i k, HasDerivAt (fun s => momentum (q s B) i k)
    (push (q t B) i k-div D (q t) B l u w (fp L hL i k)) t
  energy : ∀ B l u w i, HasDerivAt (fun s => totalE L hL (q s B) i)
    (power L hL (q t B) i-div D (q t) B l u w (fe L hL i)) t

structure SourceStep (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (h : ℝ) (q u e : Cell) : Prop where
  mass : ∀ i, (u i).ρ = (q i).ρ
  mom : ∀ i k, momentum u i k-momentum q i k = h*push e i k
  energy : ∀ i, totalE L hL u i-totalE L hL q i = h*power L hL e i

structure FVStep (D : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (h : ℝ) (q r e : Row) : Prop where
  faces : Contacts D L hL e
  mass : ∀ B l u w i, (r B i).ρ-(q B i).ρ = h*(-div D e B l u w (fm i))
  mom : ∀ B l u w i k, momentum (r B) i k-momentum (q B) i k =
    h*(push (e B) i k-div D e B l u w (fp L hL i k))
  energy : ∀ B l u w i, totalE L hL (r B) i-totalE L hL (q B) i =
    h*(power L hL (e B) i-div D e B l u w (fe L hL i))

theorem evolve {q : ℝ → Row} (hf : Contacts D L hL (q t))
    (hs : ∀ B, SolveAt L hL (fun s => q s B) t) : Evolution D L hL q t := by
  refine ⟨hf,?_,?_,?_⟩
  · intro B l u w i
    rw [div_mass _ _ _ _ hf,neg_zero]
    exact (hs B).mass i
  · intro B l u w i k
    rw [div_mom _ _ _ _ hf,sub_zero]
    exact (hs B).mom i k
  intro B l u w i
  rw [div_total _ _ _ _ hf,sub_zero]
  exact (hs B).energy i

theorem advance {q r e : Row} {h : ℝ} (hf : Contacts D L hL e)
    (hs : ∀ B, SourceStep L hL h (q B) (r B) (e B)) : FVStep D L hL h q r e := by
  refine ⟨hf,?_,?_,?_⟩
  · intro B l u w i
    rw [div_mass _ _ _ _ hf,neg_zero,mul_zero,sub_eq_zero]
    exact (hs B).mass i
  · intro B l u w i k
    rw [div_mom _ _ _ _ hf,sub_zero]
    exact (hs B).mom i k
  intro B l u w i
  rw [div_total _ _ _ _ hf,sub_zero]
  exact (hs B).energy i

theorem local_step {q r e : Row} {h : ℝ} (hs : FVStep D L hL h q r e) :
    SourceStep L hL h (q B) (r B) (e B) := by
  constructor
  · intro i
    have hx := hs.mass B B B (fun _ => 1) i
    rwa [div_mass _ _ _ _ hs.faces,neg_zero,mul_zero,sub_eq_zero] at hx
  · intro i k
    have hx := hs.mom B B B (fun _ => 1) i k
    rwa [div_mom _ _ _ _ hs.faces,sub_zero] at hx
  intro i
  have hx := hs.energy B B B (fun _ => 1) i
  rwa [div_total _ _ _ _ hs.faces,sub_zero] at hx

theorem local_evolution {q : ℝ → Row} (hs : Evolution D L hL q t) :
    SolveAt L hL (fun s => q s B) t := by
  constructor
  · intro i
    have hx := hs.mass B B B (fun _ => 1) i
    rwa [div_mass _ _ _ _ hs.faces,neg_zero] at hx
  · intro i k
    have hx := hs.mom B B B (fun _ => 1) i k
    rwa [div_mom _ _ _ _ hs.faces,sub_zero] at hx
  intro i
  have hx := hs.energy B B B (fun _ => 1) i
  rwa [div_total _ _ _ _ hs.faces,sub_zero] at hx

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.evolve
#print axioms Kasumi.BuriedFV.advance
#print axioms Kasumi.BuriedFV.local_step
#print axioms Kasumi.BuriedFV.local_evolution
