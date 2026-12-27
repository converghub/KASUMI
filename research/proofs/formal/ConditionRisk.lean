import ConditionHeat

/-! The exact conditional minimax loss in the six-component maximum norm equals half the attainable shock-heat width. Every off-center scalar estimate pays its displacement. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : Data} {P : List Device} {f : Device}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {l u t K : ℝ} {H : List ℝ}
variable (h : Basis o a) (he : LimitsOf o P l u)

noncomputable def risk (o : Data) (a : Range) (t l u : ℝ) :=
  (valueAt o a t l-valueAt o a t u)/2
noncomputable def best (o : Data) (a : Range) (t l u : ℝ) :=
  (valueAt o a t l+valueAt o a t u)/2
def Reliable (o : Data) (P : List Device) (H : List ℝ) (K : ℝ) (O : BuriedFV.Components) :=
  ∀ A : Train a, Measured D g y₀ α o P A →
    BuriedFV.Within K (BuriedFV.exactTerms D α L hL g y₀ A H) O

include h he
theorem price (ht : t∈Set.Icc 0 (window a)) (c K : ℝ) :
    (∀ A : Train a, Measured D g y₀ α o P A → |readShock D g y₀ α L hL A t-c|≤K) ↔
      risk o a t l u+|c-best o a t l u|≤K := by
  have hr := heat_range D g y₀ α L hL h he ht
  have hv := true_ends h he ht.1
  unfold risk best
  constructor
  · intro hb
    obtain ⟨T,hT,h₁⟩ := (hr _).mpr (Set.left_mem_Icc.mpr hv)
    obtain ⟨S,hS,h₂⟩ := (hr _).mpr (Set.right_mem_Icc.mpr hv)
    have hx := abs_le.mp (hb T hT)
    have hy := abs_le.mp (hb S hS)
    rw [add_comm,←le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [h₁,h₂,hx.1,hy.2]
  intro hb T hT
  have hx := (hr _).mp ⟨T,hT,rfl⟩
  rw [add_comm,←le_sub_iff_add_le,abs_le] at hb
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hb.1,hb.2]

theorem optimal (w : BuriedFV.Schedule a H) (K : ℝ) :
    (∃ O, Reliable (a:=a) D g y₀ α L hL o P H K O) ↔ risk o a H.sum l u≤K := by
  have hc := fun c => price D g y₀ α L hL h he (BuriedFV.allowed_time w) c K
  constructor
  · rintro ⟨O,hO⟩
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((hc O.shock).mp fun _ ha => (hO _ ha).shock)
  intro hk
  let z := best o a H.sum l u
  have hh := (hc z).mpr (by simpa only [z,sub_self,abs_zero,add_zero])
  exact ⟨_,fun _ ha => (joint_value D g y₀ α L hL h.length h.sample w ha.1 K z).mpr (hh _ ha)⟩

omit he in
theorem analytic_range (P : List Device) (h₁ : Okay a P) (ha : Measured D g y₀ α o P A)
    (w : BuriedFV.Schedule a H) :
    ∃ z y, LimitsOf o P z y ∧ ∀ K,
    (∃ O, Reliable (a:=a) D g y₀ α L hL o P H K O) ↔ risk o a H.sum z y≤K := by
  obtain ⟨z,y,hy⟩ := has_ends D g y₀ α h h₁ ha
  exact ⟨z,y,hy,optimal D g y₀ α L hL h hy w⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.price
#print axioms Kasumi.Condition.optimal
#print axioms Kasumi.Condition.analytic_range
