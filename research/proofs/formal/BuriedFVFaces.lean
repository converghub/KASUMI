import BuriedFVSource

/-! Mass, momentum, and total energy flux through each Cartesian face in a row translating at speed D. The two one-sided conservative fluxes agree. The centered trace thus also equals each one-sided trace. -/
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

open EulerRay (Axis mass mom)
open FrontHeat (Admissible)
def normal (D : ℝ) (k : V) : Axis V :=
  ⟨fun u => if u=k then 1 else 0, if k=0 then D else 0⟩

def neighbour (B C : ℝ) (k : V) := if k=2 then C else B

structure Contacts (D : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (q : Row) : Prop where
  trace : ∀ (B C : ℝ) (k : V) (i : I),
    Admissible (g L hL i) (normal D k).ν (normal D k).D (q B i) (q (neighbour B C k) i)

abbrev Observable := Axis V → Cell → ℝ

def flux (D : ℝ) (q : Row) (k : V) (B C : ℝ) (F : Observable) :=
  (F (normal D k) (q B) + F (normal D k) (q C))/2

def div (D : ℝ) (q : Row) (B l u : ℝ) (w : V → ℝ) (F : Observable) :=
  ∑ k, w k*(flux D q k B (neighbour B u k) F-flux D q k (neighbour B l k) B F)

def fm (i : I) : Observable := fun n q => mass n (q i)
def fp (i : I) (k : V) : Observable := fun n q => mom (g L hL i) n (q i) k
def fe (i : I) : Observable := fun n q => EulerRay.total (g L hL i) n (q i)

theorem contacts : Contacts D L hL (row a D α z d) := by
  constructor
  intro B C k i
  have hn : ∑ u, ((normal D k).ν u)^2 = 1 := by simp [normal]
  by_cases hk : k=2
  · subst k
    have hz (y : ℝ) : NormalTrace.u (normal D 2).ν (row a D α z d y i) = 0 := by
      simp [NormalTrace.u,normal,row,phase,flow]
    have hj (y : ℝ) :
        NormalTrace.j (normal D 2).ν (normal D 2).D (row a D α z d y i) = 0 := by
      rw [NormalTrace.j,hz]
      simp [normal]
    refine ⟨⟨?_,?_,?_⟩,hn,Or.inr ⟨rfl,.inl rfl⟩⟩
    · rw [hj,hj]
    · intro b
      rw [hj,hj,zero_mul,zero_mul]
      rfl
    rw [hz,hz]
    simp [normal]
  rw [neighbour,if_neg hk]
  exact ⟨⟨rfl,fun _ => rfl,rfl⟩,hn,.inr ⟨rfl,.inl rfl⟩⟩

theorem div_zero {q : Row} (l u : ℝ) (w : V → ℝ) (F : Observable)
    (h : ∀ C k, F (normal D k) (q B) = F (normal D k) (q (neighbour B C k))) :
    div D q B l u w F = 0 := by
  apply sum_eq_zero
  intro k _
  rw [flux,flux,←h,←h,sub_self,mul_zero]

variable {q : Row} (hq : Contacts D L hL q) (l u : ℝ) (w : V → ℝ) (i : I)
include hq
theorem div_mass : div D q B l u w (fm i) = 0 :=
  div_zero _ _ _ _ _ _ fun C k => (hq.trace B C k i).1.mass

theorem div_mom (r : V) : div D q B l u w (fp L hL i r) = 0 :=
  div_zero _ _ _ _ _ _ fun C k => (hq.trace B C k i).1.momentum r

theorem div_total : div D q B l u w (fe L hL i) = 0 :=
  div_zero _ _ _ _ _ _ fun C k => (hq.trace B C k i).1.energyFlux

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.contacts
#print axioms Kasumi.BuriedFV.div_zero
#print axioms Kasumi.BuriedFV.div_mass
#print axioms Kasumi.BuriedFV.div_mom
#print axioms Kasumi.BuriedFV.div_total
