import ImpactThermometryStrip

/-! Sharp open energy and dissipation intervals at every fixed temperature up to 7/4.
The extremal pressures differ. Mixing the two closed quotes preserves the temperature. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Quadratic Set

variable {T u q L H : ℝ} {x y : Quote}

theorem levelLo_feasible (ht : 0 ≤ T) (hm : T ≤ 11/4) :
    Feasible (sensor 1 1 0 0 0 A) (levelLo T) (11/2-T,T) := by
  rintro (⟨(_|_),(_|_)⟩|(_|_)) <;>
    simp [sensor,threshold,Quadratic.lower,Quadratic.upper,supportPlane,A,eval,normSq,levelLo] <;>
    linarith [mul_nonneg ht (sub_nonneg.mpr hm)]

theorem levelHi_feasible (ht : 0 ≤ T) (hm : T ≤ 7/4) :
    Feasible (sensor 1 1 0 0 0 A) (levelHi T) (7,T) := by
  rintro (⟨(_|_),(_|_)⟩|(_|_)) <;>
    simp [sensor,threshold,Quadratic.lower,Quadratic.upper,supportPlane,A,eval,normSq,levelHi] <;>
    linarith [mul_nonneg ht (sub_nonneg.mpr hm)]

theorem interpolate_level (hl : Feasible (sensor 1 1 0 0 0 A) L x)
    (hh : Feasible (sensor 1 1 0 0 0 A) H y)
    (hp : 0 < x.1) (ht : 0 < x.2) (hu : u ∈ Ioo L H) :
    ∃ F, BoundedLaw 1 F ∧ Reads A F ∧ F (pair 1 0) = u ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = 1 ∧ tval F (pair 1 0) = a*x.2+b*y.2 := by
  obtain ⟨f,hf,hr⟩ := tight_table one_pos fits
  have hlt := hu.1.trans hu.2
  have hd := sub_pos.mpr hlt
  let a := (H-u)/(H-L)
  let b := (u-L)/(H-L)
  have ha : 0 < a := div_pos (sub_pos.mpr hu.2) hd
  have hb : 0 < b := div_pos (sub_pos.mpr hu.1) hd
  have hab : a+b = 1 := by unfold a b; field_simp
  have he : a*L+b*H = u := by unfold a b; field_simp; ring
  obtain ⟨G,hG,hfit,hu',ht'⟩ := mix_law hf hr hl hh hlt ha hb hab
    (add_pos_of_pos_of_nonneg (mul_pos ha hp) (mul_nonneg hb.le (sensor_axes hh).1))
    (add_pos_of_pos_of_nonneg (mul_pos ha ht) (mul_nonneg hb.le (sensor_axes hh).2))
  exact ⟨G,hG,reads_fits hr hfit,hu'.trans he,a,b,ha,hb,hab,ht'⟩

theorem small_energy (ht : 0 < T) (hm : T ≤ 7/4) :
    (∃ F, BoundedLaw 1 F ∧ Reads A F ∧ tval F (pair 1 0) = T ∧
      F (pair 1 0) = u) ↔ u ∈ Ioo (levelLo T) (levelHi T) := by
  constructor
  · rintro ⟨F,hf,hr,rfl,rfl⟩
    exact energy_strip hf hr
  intro hu
  obtain ⟨F,hf,hr,he,a,b,_,_,hab,hT⟩ := interpolate_level
    (levelLo_feasible ht.le (by linarith)) (levelHi_feasible ht.le hm)
    (by dsimp; linarith) ht hu
  dsimp at hT
  rw [←add_mul,hab,one_mul] at hT
  exact ⟨F,hf,hr,hT,he⟩

theorem small_heat (ht : 0 < T) (hm : T ≤ 7/4) :
    (∃ F, BoundedLaw 1 F ∧ Reads A F ∧ tval F (pair 1 0) = T ∧
      dissipation A false true F = q) ↔ q ∈ Ioo (64-levelHi T) (64-levelLo T) := by
  constructor
  · rintro ⟨F,hf,hr,hT,rfl⟩
    have he := (small_energy ht hm).mp ⟨F,hf,hr,hT,rfl⟩
    rw [heat_eq hr]
    exact ⟨by linarith [he.2],by linarith [he.1]⟩
  rintro ⟨hl,hh⟩
  obtain ⟨F,hf,hr,hT,he⟩ :=
    (small_energy ht hm (u := 64-q)).mpr ⟨by linarith,by linarith⟩
  exact ⟨F,hf,hr,hT,by rw [heat_eq hr,he,sub_sub_cancel]⟩

theorem open_constraints {l h y r : ℝ} (hlh : l < h) :
    (∀ q ∈ Ioo l h, |q-y| ≤ r) ↔ y-r ≤ l ∧ h ≤ y+r := by
  rw [show (∀ q ∈ Ioo l h, |q-y| ≤ r) ↔ |y-(l+h)/2| + (h-l)/2 ≤ r from
    Interface.Germ.open_minimax hlh y r,←le_sub_iff_add_le,abs_le]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem level_risk (ht : 0 < T) (hm : T ≤ 7/4) (y r : ℝ) :
    (∀ F, BoundedLaw 1 F → Reads A F → tval F (pair 1 0) = T →
      |dissipation A false true F-y| ≤ r) ↔ y-r ≤ 64-levelHi T ∧ 64-levelLo T ≤ y+r := by
  rw [←open_constraints (sub_lt_sub_left (level_gap ht.le hm) 64)]
  constructor
  · intro he q hq
    obtain ⟨F,hf,hr,hT,rfl⟩ := (small_heat ht hm).mpr hq
    exact he F hf hr hT
  exact fun he F hf hr hT => he _ ((small_heat ht hm).mp ⟨F,hf,hr,hT,rfl⟩)

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.levelLo_feasible
#print axioms Kasumi.Impact.Envelope.Thermometer.levelHi_feasible
#print axioms Kasumi.Impact.Envelope.Thermometer.interpolate_level
#print axioms Kasumi.Impact.Envelope.Thermometer.small_energy
#print axioms Kasumi.Impact.Envelope.Thermometer.small_heat
#print axioms Kasumi.Impact.Envelope.Thermometer.open_constraints
#print axioms Kasumi.Impact.Envelope.Thermometer.level_risk
