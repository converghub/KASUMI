import ConditionGeneral

/-! For arbitrary disconnected posteriors the lower and upper shock heat are both attained. Only those two values are needed for exact joint minimax optimality. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {S : List Band} {P : List Device}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {l u t K : ℝ} {H : List ℝ}
variable (h : Basis o a) (he : Extremes o S l u)

include h
theorem extreme_attained (hx : Legal (matrices o) S (limitsQ o) x)
    (ht : t∈Set.Icc 0 (window a)) :
    ∃ A : Train a, Conforms D g y₀ α o S A ∧ valueAt o a t x=readShock D g y₀ α L hL A t := by
  obtain ⟨A,hA,rfl⟩ := (conforms_iff D g y₀ α h S x).mp hx
  exact ⟨A,hA,(thermal D g y₀ α h.sample L hL ht h.length hA.1).1.symm⟩

include he
theorem physical_band (ht : t∈Set.Icc 0 (window a)) (ha : Conforms D g y₀ α o S A) :
    readShock D g y₀ α L hL A t∈Set.Icc (valueAt o a t u) (valueAt o a t l) := by
  have hx := between_extrema he ((conforms_iff D g y₀ α h S _).mpr ⟨A,ha,rfl⟩)
  obtain ⟨hl,hv⟩ := broad_factor h he ht.1
  rw [(thermal D g y₀ α h.sample L hL ht h.length ha.1).1]
  exact ⟨decreasing (hl.trans_le hx.1) hx.2 hv,decreasing hl hx.1 hv⟩

theorem nonlinear_price (ht : t∈Set.Icc 0 (window a)) (c K : ℝ) :
    (∀ A : Train a, Conforms D g y₀ α o S A → |readShock D g y₀ α L hL A t-c|≤K) ↔
      risk o a t l u+|c-best o a t l u|≤K := by
  unfold risk best
  constructor
  · intro hb
    obtain ⟨T,hT,h₁⟩ := extreme_attained D g y₀ α L hL h he.upper.legal ht
    obtain ⟨U,hU,h₂⟩ := extreme_attained D g y₀ α L hL h he.lower.legal ht
    have hx := abs_le.mp (hb T hT)
    have hy := abs_le.mp (hb U hU)
    rw [add_comm,←le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [h₁,h₂,hx.1,hy.2]
  intro hb T hT
  have hx := physical_band D g y₀ α L hL h he ht hT
  rw [add_comm,←le_sub_iff_add_le,abs_le] at hb
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hb.1,hb.2]

theorem nonlinear_optimal (w : BuriedFV.Schedule a H) (K : ℝ) :
    Attain D g y₀ α L hL (Conforms (a:=a) D g y₀ α o S) H K ↔ risk o a H.sum l u≤K := by
  have hc := fun c => nonlinear_price D g y₀ α L hL h he (BuriedFV.allowed_time w) c K
  constructor
  · rintro ⟨O,hO⟩
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((hc O.shock).mp fun _ ha => (hO _ ha).shock)
  intro hk
  let z := best o a H.sum l u
  have hh := (hc z).mpr (by simpa only [z,sub_self,abs_zero,add_zero])
  exact ⟨_,fun _ ha => (joint_value D g y₀ α L hL h.length h.sample w ha.1 K z).mpr (hh _ ha)⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.extreme_attained
#print axioms Kasumi.Condition.physical_band
#print axioms Kasumi.Condition.nonlinear_price
#print axioms Kasumi.Condition.nonlinear_optimal
