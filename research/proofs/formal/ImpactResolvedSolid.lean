import ImpactResolvedShock

/-! The solid calibration need only specify isentropes. An entropy
relabeling independent of specific volume does not change any of the
prices. Equal specific volumes require no solid calibration at all. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled PhaseAffine Flow
open Interface (Caloric SolidState SolidFront)

variable {l r : Body} {x : X} {G : Graph} {n : Vec} {D A a b : ℝ}
  {u v : Caloric}

def Represents (v u : Caloric) :=
  ∃ f : ℝ → ℝ, ∀ τ, 0 < τ → ∀ s, v.U τ (f s) = u.U τ s

theorem represents_self (u : Caloric) : Represents u u := ⟨id,fun _ _ _ => rfl⟩

def entropy (v : Caloric) (l : Body) (x : X) :=
  Function.invFun (v.U (Interface.volume l x)) (l.e x)

theorem entropy_exact (hl : SolidState l x n u a) : entropy u l x = a := by
  rw [entropy,hl.energy]
  exact Function.leftInverse_invFun
    (u.increases _ (inv_pos.mpr hl.density)).injective a

theorem entropy_relabel (hl : SolidState l x n u a) {f : ℝ → ℝ}
    (hf : ∀ τ, 0 < τ → ∀ s, v.U τ (f s) = u.U τ s) : entropy v l x = f a := by
  have ht : 0 < Interface.volume l x := inv_pos.mpr hl.density
  rw [entropy,hl.energy,←hf _ ht]
  exact Function.leftInverse_invFun (v.increases _ ht).injective (f a)

def downstream (l r : Body) (x : X) (m : ℝ) :=
  if 0 ≤ m then Interface.volume r x else Interface.volume l x

def solidShock (v : Caloric) (l r : Body) (x : X) (m : ℝ) :=
  if l.ρ x = r.ρ x then m * (r.e x - l.e x) else
    let τ := downstream l r x m
    m * (v.U τ (entropy v r x) - v.U τ (entropy v l x))

theorem solid_zero (v : Caloric) (l r : Body) (x : X) : solidShock v l r x 0 = 0 := by
  simp [solidShock]

theorem body_flux (hf : Frame G x n D A) (l : Body) :
    carrier G x l = A * Interface.rate l x n D := by
  rw [carrier,area_normal hf,Interface.normal_mass]

theorem solid_direction (hf : Frame G x n D A) (h : SolidFront l r x n D u a b) :
    carrier G x l ≠ 0 ∧
    (0 < carrier G x l ↔ 0 < Interface.rate l x n D) ∧
    (carrier G x l < 0 ↔ Interface.rate l x n D < 0) := by
  rw [body_flux hf]
  exact ⟨mul_ne_zero hf.area.ne' h.crossing,mul_pos_iff_of_pos_left hf.area,
    by rw [←not_le,←not_le,mul_nonneg_iff_of_pos_left hf.area]⟩

theorem solid_exact (hf : Frame G x n D A) (h : SolidFront l r x n D u a b)
    (hc : l.ρ x ≠ r.ρ x → Represents v u) :
    solidShock v l r x (carrier G x l) =
      A * Interface.heating l r x n D u a b := by
  have hm : 0 ≤ carrier G x l ↔ 0 ≤ Interface.rate l x n D := by
    rw [body_flux hf,mul_nonneg_iff_of_pos_left hf.area]
  by_cases hd : l.ρ x = r.ρ x
  · rw [solidShock,if_pos hd,body_flux hf,h.right.energy,h.left.energy]
    simp only [Interface.heating,Interface.volume,hd,ite_self,mul_assoc]
  obtain ⟨f,hf'⟩ := hc hd
  have ht : 0 < downstream l r x (carrier G x l) := by
    unfold downstream
    split
    · exact inv_pos.mpr h.right.density
    exact inv_pos.mpr h.left.density
  simp only [solidShock,if_neg hd,entropy_relabel h.right hf',entropy_relabel h.left hf',
    hf' _ ht]
  simp only [downstream,hm,Interface.heating]
  rw [body_flux hf,mul_assoc]

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.represents_self
#print axioms Kasumi.Impact.Atlas.Resolved.entropy_exact
#print axioms Kasumi.Impact.Atlas.Resolved.entropy_relabel
#print axioms Kasumi.Impact.Atlas.Resolved.solid_zero
#print axioms Kasumi.Impact.Atlas.Resolved.body_flux
#print axioms Kasumi.Impact.Atlas.Resolved.solid_direction
#print axioms Kasumi.Impact.Atlas.Resolved.solid_exact
