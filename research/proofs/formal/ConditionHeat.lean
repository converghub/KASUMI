import ConditionMeasured

/-! The attainable shock heat is exactly the interval obtained by inverting the two product endpoints. Both endpoint values are attained. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : Data} {P : List Device} {f : Device}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {l u t K : ℝ} {H : List ℝ}

def LimitsOf (o : Data) (P : List Device) := Ends (matrices o) (tests o P) (limitsQ o)
noncomputable def valueAt (o : Data) (a : Range) (t : ℝ) :=
  heat a o.n o.s t (realRow o.raw)
noncomputable def slopeAt (o : Data) (a : Range) (t : ℝ) :=
  numerator a o.n o.s t (realRow o.raw)

theorem has_ends (h : Basis o a) (hp : Okay a P) (ha : Measured D g y₀ α o P A) :
    ∃ l u, LimitsOf o P l u :=
  ends (oriented h hp) ((possible_iff D g y₀ α h P).mpr ⟨_,ha⟩)

theorem underlying (h : Basis o a) (he : LimitsOf o P l u) :
    ∃ l' u', Limits a o.n o.s o.ε (realRow o.raw) l' u' ∧ l'≤l ∧ u≤u' := by
  have hn := h.length
  have hl := least he
  have hu := greatest he
  have hc := (plain_iff h).mp ⟨hl.1,hl.2.1⟩
  have hd := (plain_iff h).mp ⟨hu.1,hu.2.1⟩
  obtain ⟨p,q,h₀⟩ := (available (by omega : 0<o.n) h.sample).mp ⟨l,hc⟩
  exact ⟨p,q,h₀,((h₀.exact _).mp hc).1,((h₀.exact _).mp hd).2⟩

theorem factor (h : Basis o a) (he : LimitsOf o P l u) (ht : 0≤t) :
    0<l ∧ 0≤slopeAt o a t := by
  have hn := h.length
  obtain ⟨p,q,h₀,hs,_⟩ := underlying h he
  exact ⟨(limits_first h₀).trans_le hs,limits_factor h₀ ht (by omega)⟩

theorem heat_range (h : Basis o a) (he : LimitsOf o P l u)
    (ht : t∈Set.Icc 0 (window a)) (q : ℝ) :
    (∃ A : Train a, Measured D g y₀ α o P A ∧ q=readShock D g y₀ α L hL A t) ↔
      q ∈ Set.Icc (valueAt o a t u) (valueAt o a t l) := by
  have hv := factor h he ht.1
  rw [valueAt,←combined hv.1 he.ordered hv.2]
  constructor
  · rintro ⟨A,ha,rfl⟩
    exact ⟨_,(he.exact _).mp (enters_table D g y₀ α h ha),(thermal D g y₀ α h.sample L hL ht h.length ha.1).1⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨A,ha,rfl⟩ := (legal_iff D g y₀ α h P x).mp ((he.exact _).mpr hx)
  exact ⟨A,ha,(thermal D g y₀ α h.sample L hL ht h.length ha.1).1.symm⟩

theorem true_ends (h : Basis o a) (he : LimitsOf o P l u) (ht : 0≤t) :
    valueAt o a t u≤valueAt o a t l :=
  decreasing ((factor h he ht).1) he.ordered ((factor h he ht).2)

end Kasumi.Condition
#print axioms Kasumi.Condition.has_ends
#print axioms Kasumi.Condition.underlying
#print axioms Kasumi.Condition.factor
#print axioms Kasumi.Condition.heat_range
#print axioms Kasumi.Condition.true_ends
