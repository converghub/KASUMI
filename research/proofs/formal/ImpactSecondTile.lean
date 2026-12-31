import ImpactLedger
import ImpactEntropy

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! A tile stores an Eulerian entropy current, the local production per
unit volume, and its tested boundary terms. The argument of the slip
functional is already a trace on the physical join. The two strips may
be tested independently away from it. -/

structure Tile where
  flux : Current
  rate : Scalar
  first : Scalar → ℝ
  last : Scalar → ℝ
  outer : Scalar → ℝ
  slip : Scalar → ℝ

def beside (m : Line) (U V : Tile) : Tile where
  flux := fun k => Entropy.beside m (U.flux k) (V.flux k)
  rate := Entropy.beside m U.rate V.rate
  first := U.first + V.first
  last := U.last + V.last
  outer := U.outer + V.outer
  slip := U.slip + V.slip

def across (t : ℝ) (U V : Tile) : Tile where
  flux := fun k => Entropy.across t (U.flux k) (V.flux k)
  rate := Entropy.across t U.rate V.rate
  first := U.first
  last := V.last
  outer := U.outer + V.outer
  slip := U.slip + V.slip

def exposed (a e : ℝ) (l r : Line) (b : Bool) (C : Current) (φ : Scalar) :=
  sign b * side a e l r (test φ C) 2 (if b then 1 else 0) +
    (side a e l r (test φ C) 3 1 - side a e l r (test φ C) 3 0)

def Clear (b : Bool) (φ : Scalar) :=
  ∀ z : X, z 2 = (if b then 1 else 0) ∨ z 3 = 0 ∨ z 3 = 1 → φ z = 0

def supply (φ : Scalar) (T : Tile) : Scalar := fun z => φ z * T.rate z

/-- The two longitudinal face fluxes have the same orientation.
J records only shock production. The signed lip flux is accounted
for separately so it survives passage to continuous test traces. -/
structure Law (φ : Scalar) (b : Bool) (a e : ℝ) (l r : Line) (T : Tile)
    (L R J : ℝ) : Prop where
  ordered : Ordered a e l r
  tested : IntegrableOn (work φ T.flux) (region a e l r) volume
  source : IntegrableOn (supply φ T) (region a e l r) volume
  nonneg : ∀ z ∈ region a e l r, 0 ≤ T.rate z
  friction : ∀ ψ, (∀ z, 0 ≤ ψ z) → 0 ≤ T.slip ψ
  initial : (∀ z : X, z 0 = a → φ z = 0) → T.first φ = 0
  terminal : (∀ z : X, z 0 = e → φ z = 0) → T.last φ = 0
  sides : Clear b φ → T.outer φ = 0
  equation : bulk a e l r (work φ T.flux) + bulk a e l r (supply φ T) +
    T.slip (φ ∘ lip b) + J = T.last φ - T.first φ + (R - L) + T.outer φ

variable {φ : Scalar} {b : Bool} {a t e : ℝ} {l m r : Line} {U V : Tile}
  {L M N R P Q J : ℝ}

theorem exposed_zero (h : Clear b φ) (a e : ℝ) (l r : Line) (C : Current) :
    exposed a e l r b C φ = 0 := by
  have hy (p : Vec) :
      φ (chart l r ((2 : Slot).insertNth (if b then 1 else 0) p)) = 0 :=
    h _ (Or.inl rfl)
  have hz (p : Vec) (v : ℝ) (hv : v = 0 ∨ v = 1) :
      φ (chart l r ((3 : Slot).insertNth v p)) = 0 := h _ (Or.inr hv)
  simp only [exposed,side,test,hy,fun p => hz p 1 (Or.inr rfl),
    fun p => hz p 0 (Or.inl rfl),zero_mul,mul_zero,integral_zero,sub_zero,add_zero]

theorem slice_off (h : ∀ z : X, z 0 = t → φ z = 0) (x y : ℝ) (C : Current) :
    slice t x y (test φ C) = 0 := by
  have e (p : Vec) : φ ![t,x+(y-x)*p 0,p 1,p 2] = 0 := h _ rfl
  simp only [slice,test,e,zero_mul,mul_zero,integral_zero]

theorem exposed_split (a e : ℝ) (l r : Line) (b : Bool) (C : Current) (φ : Scalar) :
    walls a e l r (test φ C) = exposed a e l r b C φ -
      sign b * side a e l r (test φ C) 2 (if b then 0 else 1) := by
  cases b <;> simp [walls,exposed,sign] <;> ring

theorem spatial (h : Law φ b a e l m U L M P) (k : Law φ b a e m r V N R Q)
    (hj : N - M = J) :
    Law φ b a e l r (beside m U V) L R (P+Q+J) := by
  obtain ⟨hi,he⟩ := Partition.merge_space (k := work φ (beside m U V).flux)
    h.ordered k.ordered h.tested k.tested (by
      intro z
      simp only [work,beside,Entropy.beside]
      split <;> rfl)
  obtain ⟨is,hs⟩ := Partition.merge_space (k := supply φ (beside m U V))
    h.ordered k.ordered h.source k.source (by
      intro z
      simp only [supply,beside,Entropy.beside]
      split <;> rfl)
  refine ⟨fun y hy => (h.ordered _ hy).trans (k.ordered _ hy),hi,is,?_,
    fun ψ hp => add_nonneg (h.friction ψ hp) (k.friction ψ hp),?_,?_,?_,?_⟩
  · intro z hz
    simp only [beside,Entropy.beside]
    split
    · rename_i hx
      exact h.nonneg z ⟨hz.1,⟨hz.2.1.1,hx⟩,hz.2.2⟩
    rename_i hx
    exact k.nonneg z ⟨hz.1,⟨(not_le.mp hx).le,hz.2.1.2⟩,hz.2.2⟩
  · intro hp
    simp only [beside,Pi.add_apply,h.initial hp,k.initial hp,add_zero]
  · intro hp
    simp only [beside,Pi.add_apply,h.terminal hp,k.terminal hp,add_zero]
  · intro hp
    simp only [beside,Pi.add_apply,h.sides hp,k.sides hp,add_zero]
  rw [he,hs]
  simp only [beside,Pi.add_apply]
  linear_combination h.equation + k.equation - hj

theorem temporal (h : Law φ b a t l r U L M P) (k : Law φ b t e l r V N R Q)
    (ha : a ≤ t) (he : t ≤ e) (hc : U.last φ = V.first φ) :
    Law φ b a e l r (across t U V) (L+N) (M+R) (P+Q) := by
  obtain ⟨hi,hx⟩ := Partition.merge_time (k := work φ (across t U V).flux)
    ha he h.ordered k.ordered h.tested k.tested (by
      intro z
      simp only [work,across,Entropy.across]
      split <;> rfl)
  obtain ⟨is,hs⟩ := Partition.merge_time (k := supply φ (across t U V))
    ha he h.ordered k.ordered h.source k.source (by
      intro z
      simp only [supply,across,Entropy.across]
      split <;> rfl)
  refine ⟨?_,hi,is,?_,fun ψ hp => add_nonneg (h.friction ψ hp) (k.friction ψ hp),
    h.initial,k.terminal,?_,?_⟩
  · intro y hy
    rcases le_total y t with ht|ht
    · exact h.ordered y ⟨hy.1,ht⟩
    exact k.ordered y ⟨ht,hy.2⟩
  · intro z hz
    simp only [across,Entropy.across]
    split
    · rename_i ht
      exact h.nonneg z ⟨⟨hz.1.1,ht⟩,hz.2⟩
    rename_i ht
    exact k.nonneg z ⟨⟨(not_le.mp ht).le,hz.1.2⟩,hz.2⟩
  · intro hp
    simp only [across,Pi.add_apply,h.sides hp,k.sides hp,add_zero]
  rw [hx,hs]
  simp only [across,Pi.add_apply]
  linear_combination h.equation + k.equation + hc

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.exposed_zero
#print axioms Kasumi.Impact.Film.Second.slice_off
#print axioms Kasumi.Impact.Film.Second.exposed_split
#print axioms Kasumi.Impact.Film.Second.spatial
#print axioms Kasumi.Impact.Film.Second.temporal
