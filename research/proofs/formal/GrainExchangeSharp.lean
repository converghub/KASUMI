import GrainExchangeMAC
import GrainExchangePlug

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! One cell with six distinct, free exterior faces realizes the limiting
case for any finite nonempty collection of grains and any positive ratio.
This certificate concerns the class of transfer matrices, which includes
stencils clamped to a single cell. -/

def exterior : Pairing Unit Slot where
  dir := Prod.fst
  sideFace := fun _ q => q
  consistent := fun _ _ => rfl
  used := fun f => ⟨(),f,rfl⟩
  free := fun _ => true

def concentrated (Q : Type*) : Stencil Q Unit where
  w := fun _ _ => 1
  nonneg := fun _ _ => zero_le_one
  partition := by simp

variable {B : Type*} [Fintype B] [Nonempty B] (g : B → Grain)
variable {k : ℝ} (hk : 0 < k)

def allMass := ∑ b, (g b).M

theorem mass_strict : 0 < allMass g := by
  unfold allMass
  exact sum_pos (fun b _ => (g b).mass) univ_nonempty

def packed (hk : 0 < k) : Exchange B Unit Slot where
  body := g
  cell := fun _ => allMass g / k
  pos := fun _ => div_pos (mass_strict g) hk
  grid := mac exterior
  map := concentrated _

theorem packed_ratio : uniformRatio (packed g hk) k := by
  intro i
  change (∑ q, 1 * nodeMass g q) = k * (allMass g / k)
  rw [Fintype.sum_prod_type,mul_div_cancel₀ _ hk.ne']
  simp only [one_mul,nodeMass,six_mass,allMass]

def packedLoss (hk : 0 < k) (θ : ℝ) :=
  let a := packed g hk
  let u := stream a (unit 0)
  reduction a u 0 (trial a u 0 (factor a) θ)

theorem attained (θ : ℝ) :
    packedLoss g hk θ = (allMass g / (1+k)) * (θ * (2-θ)) := by
  unfold packedLoss
  rw [plug_drop (packed g hk) (fun _ => rfl) (packed_ratio g hk),dot_axis]
  change allMass g * (θ/(1+k)) * (2-θ) * 1 = _
  ring

theorem sharp_interval (θ : ℝ) : 0 ≤ packedLoss g hk θ ↔ 0 ≤ θ ∧ θ ≤ 2 := by
  have hp := div_pos (mass_strict g) (show 0 < 1+k from add_pos zero_lt_one hk)
  rw [attained,mul_nonneg_iff_of_pos_left hp]
  constructor
  · intro h
    rcases mul_nonneg_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨h₁,sub_nonneg.mp h₂⟩
    · linarith
  · rintro ⟨h₁,h₂⟩
    exact mul_nonneg h₁ (sub_nonneg.mpr h₂)

theorem dense_overshoot {η : ℝ} (hη : 2 < η * (1+k)) :
    let a := packed g hk
    let u := stream a (unit 0)
    reduction a u 0 (scaled a u 0 (fun _ => η)) < 0 := by
  have hn : ¬0 ≤ packedLoss g hk (η*(1+k)) := by
    rw [sharp_interval]
    exact fun h => (not_le.mpr hη) h.2
  have h : trial (packed g hk) (stream (packed g hk) (unit 0)) 0
      (factor (packed g hk)) (η*(1+k)) =
      scaled (packed g hk) (stream (packed g hk) (unit 0)) 0 (fun _ => η) := by
    simp only [trial,plug_factor _ (packed_ratio g hk),mul_div_cancel_right₀ _
      (add_pos zero_lt_one hk).ne']
  dsimp only [packedLoss] at hn
  rw [h] at hn
  exact lt_of_not_ge hn

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.mass_strict
#print axioms Kasumi.GrainExchange.packed_ratio
#print axioms Kasumi.GrainExchange.attained
#print axioms Kasumi.GrainExchange.sharp_interval
#print axioms Kasumi.GrainExchange.dense_overshoot
