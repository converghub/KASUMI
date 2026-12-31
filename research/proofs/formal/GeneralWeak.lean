import GeneralSystem

/-! All equations are tested in the same space-time domain.
The jump of a deformation current is retained, including at a cut solid. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory Finset

variable {C E I : Type*} [MeasurableSpace E] [Fintype I] [Fintype C]
  {p : Flow C E I} {φ : Scalar}

theorem weak_sum {J : Bulk.Field → Current} (h : Solution p) (t : Test p.geo.zone φ)
    (r : ∀ i, Smooth (p.current i J))
    {f : C → Scalar} {a : E → ℝ}
    (d : ∀ c x, Interior p c x → (∑ i, divergence (J (p.field c i)) x) = f c x)
    (j : ∀ s, (∀ i, (p.face s i).Laws) → (∑ i, p.geo.jump (p.current i J) s) = a s) :
    p.geo.action φ (p.sumCurrent J) = p.geo.body φ f + p.geo.sheet φ a := by
  refine weak_equation h.geometry t (sum_smooth p r) ?_ ?_
  · intro c
    filter_upwards [h.interior c] with x hx
    exact (sum_rate p r c x).trans (d c x hx)
  · filter_upwards [h.transmission] with s hs
    exact (sum_jump p J s).trans (j s hs)

theorem mass_law (h : Solution p) (t : Test p.geo.zone φ) (i : I) :
    p.geo.action φ (p.current i Bulk.Field.mass) = 0 := by
  have q : p.geo.jump (p.current i Bulk.Field.mass) =ᵐ[p.geo.surface] (fun _ => 0) := by
    filter_upwards [h.transmission] with s hs
    have m := Face.Pair.mass (hs i)
    simp only [Face.Pair.massJump, Flow.face, ← normal_mass] at m
    exact m
  have d (c : C) : divergence (p.current i Bulk.Field.mass c) =ᵐ[volume.restrict (p.geo.cell c)]
      (fun _ => 0) := by
    filter_upwards [h.interior c] with x hx using (hx.laws i).mass
  rw [weak_equation h.geometry t (h.regular.mass i) d q]
  simp [Geometry.body, Geometry.sheet]

theorem momentum_law (h : Solution p) (t : Test p.geo.zone φ) (j : Axis) :
    p.geo.action φ (p.sumCurrent (fun b => b.momentum j)) =
      -p.geo.sheet φ (fun s => ∑ i, (p.face s i).surfaceForce j) := by
  have d (c : C) (x : X) (hx : Interior p c x) :
      (∑ i, divergence ((p.field c i).momentum j) x) = 0 :=
    (sum_congr rfl (fun i _ => (hx.laws i).momentum j)).trans (cancel_pairs hx.reaction j)
  have q (s : E) (hs : ∀ i, (p.face s i).Laws) :
      (∑ i, p.geo.jump (p.current i (fun b => b.momentum j)) s) =
        -(∑ i, (p.face s i).surfaceForce j) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    have m := Face.Pair.momentum (hs i) j
    simp only [Face.Pair.momentumJump, Pi.sub_apply, Flow.face, ← normal_momentum] at m
    exact m
  rw [weak_sum h t (fun i => h.regular.momentum i j)
    (f := fun _ _ => 0) (a := fun s => -(∑ i, (p.face s i).surfaceForce j)) d q]
  simp [Geometry.body, Geometry.sheet, neg_mul, integral_neg]

theorem energy_law (h : Solution p) (t : Test p.geo.zone φ) :
    p.geo.action φ (p.sumCurrent Bulk.Field.total) =
      -p.geo.sheet φ (fun s => ∑ i, (p.face s i).surfaceWork) := by
  have d (c : C) (x : X) (hx : Interior p c x) :
      (∑ i, divergence (p.field c i).total x) = 0 :=
    (sum_congr rfl (fun i _ => (hx.laws i).energy)).trans hx.energy
  have q (s : E) (hs : ∀ i, (p.face s i).Laws) :
      (∑ i, p.geo.jump (p.current i Bulk.Field.total) s) =
        -(∑ i, (p.face s i).surfaceWork) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    have m := Face.Pair.energy (hs i)
    simp only [Face.Pair.energyJump, Flow.face, ← normal_energy] at m
    exact m
  rw [weak_sum h t h.regular.energy
    (f := fun _ _ => 0) (a := fun s => -(∑ i, (p.face s i).surfaceWork)) d q]
  simp [Geometry.body, Geometry.sheet, neg_mul, integral_neg]

theorem transported {J : C → Current} (h : Solution p) (t : Test p.geo.zone φ)
    (r : Smooth J) (d : ∀ c x, Interior p c x → divergence (J c) x = 0) :
    p.geo.action φ J = p.geo.sheet φ (p.geo.jump J) := by
  have q (c : C) : divergence (J c) =ᵐ[volume.restrict (p.geo.cell c)] (fun _ => 0) := by
    filter_upwards [h.interior c] with x hx using d c x hx
  rw [weak_equation h.geometry t r q (Filter.EventuallyEq.refl _ _)]
  simp [Geometry.body]

theorem piola_law (h : Solution p) (t : Test p.geo.zone φ) (i : I) (a : Axis) :
    let J := p.current i (fun b => b.column a)
    p.geo.action φ J = p.geo.sheet φ (p.geo.jump J) :=
  transported h t (h.regular.piola i a) (fun _ _ hx => (hx.laws i).piola a)

theorem deformation_law (h : Solution p) (t : Test p.geo.zone φ) (i : I) (j a : Axis) :
    let J := p.current i (fun b => b.evolution j a)
    p.geo.action φ J = p.geo.sheet φ (p.geo.jump J) :=
  transported h t (h.regular.evolution i j a) (fun _ _ hx => (hx.laws i).evolution j a)

theorem heat_law (h : Solution p) (t : Test p.geo.zone φ) :
    p.geo.action φ (p.sumCurrent Bulk.Field.thermal) =
      p.geo.body φ (fun c x => p.compression c x + p.drag c x +
        p.visc false c x + p.visc true c x) +
      p.geo.sheet φ (fun s => p.press s + p.shock s + p.slip s) := by
  apply weak_sum h t h.regular.thermal
  · intro c x hx
    exact local_heat (p.atPoint c x) (p.solid c) hx.laws hx.reaction
      (fun _ => rfl) hx.energy
  · intro s hs
    simp only [Flow.press, Flow.shock, Flow.slip, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have m := Face.Pair.heat (hs i)
    simp only [Face.Pair.thermalJump, Flow.face, ← normal_thermal] at m
    exact m

end Kasumi.General
#print axioms Kasumi.General.weak_sum
#print axioms Kasumi.General.mass_law
#print axioms Kasumi.General.momentum_law
#print axioms Kasumi.General.energy_law
#print axioms Kasumi.General.transported
#print axioms Kasumi.General.piola_law
#print axioms Kasumi.General.deformation_law
#print axioms Kasumi.General.heat_law
