import GeneralObstruction

/-! Independent subsystems may share the same partition. Each subsystem
retains its own dissipative couplings and surface transmission laws. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory Finset

variable {C E I J : Type*} [MeasurableSpace E] (p : Flow C E I) (q : Flow C E J)

def Flow.join : Flow C E (I ⊕ J) where
  geo := p.geo
  field a := Sum.elim (p.field a) (q.field a)
  phase a := Sum.elim (p.phase a) (q.phase a)
  transfer a x := Sum.elim (fun i => Sum.elim (p.transfer a x i) (fun _ => 0))
    (fun i => Sum.elim (fun _ => 0) (q.transfer a x i))
  input a x := Sum.elim (p.input a x) (q.input a x)
  entropy a := Sum.elim (p.entropy a) (q.entropy a)
  mode s := Sum.elim (p.mode s) (q.mode s)

theorem shared_face (eq : p.geo = q.geo) (s : E) (j : J) :
    (p.join q).face s (.inr j) = q.face s j := by
  simp [Flow.face, Flow.join, eq]

theorem joined_regular (h : RegularCurrents p) (g : RegularCurrents q) :
    RegularCurrents (p.join q) :=
  ⟨Sum.rec h.mass g.mass, Sum.rec h.momentum g.momentum, Sum.rec h.energy g.energy,
    Sum.rec h.thermal g.thermal, Sum.rec h.piola g.piola, Sum.rec h.evolution g.evolution⟩

theorem joined_compatible (eq : p.geo = q.geo) (h : Compatible p) (g : Compatible q) :
    Compatible (p.join q) := by
  constructor
  · rintro (i|i) a
    · exact h.columns i a
    · simpa [Flow.join, Flow.current, eq] using g.columns i a
  · rintro (i|i) j a
    · exact h.matrix i j a
    · simpa [Flow.join, Flow.current, eq] using g.matrix i j a

variable [Fintype I] [Fintype J]
theorem join_left (c : C) (x : X) (i : I) :
    (p.join q).atPoint c x (.inl i) = p.atPoint c x i := by
  simp [Flow.atPoint, Flow.join]
  funext j
  simp [actionAt, Fintype.sum_sum_type]

theorem join_right (c : C) (x : X) (i : J) :
    (p.join q).atPoint c x (.inr i) = q.atPoint c x i := by
  simp [Flow.atPoint, Flow.join]
  funext j
  simp [actionAt, Fintype.sum_sum_type]

theorem joined_interior (c : C) (x : X) (h : Interior p c x) (g : Interior q c x) :
    Interior (p.join q) c x := by
  constructor
  · rintro (i|i)
    · rw [join_left]
      exact h.laws i
    · rw [join_right]
      exact g.laws i
  · rintro (i|i)
    · rw [join_left]
      exact h.viscosity i
    · rw [join_right]
      exact g.viscosity i
  · rintro (i|i) (j|j) k
    · exact h.reaction i j k
    · simp [Flow.join]
    · simp [Flow.join]
    · exact g.reaction i j k
  · rintro (i|i) (j|j)
    · simp only [workAt, join_left]
      exact h.dissipate i j
    · simp [Flow.join, workAt]
    · simp [Flow.join, workAt]
    · simp only [workAt, join_right]
      exact g.dissipate i j
  · simp [Flow.join, Fintype.sum_sum_type, h.energy, g.energy]

theorem joined_solution [Fintype C] (eq : p.geo = q.geo) (h : Solution p) (g : Solution q) :
    Solution (p.join q) := by
  refine ⟨h.geometry, h.cover, joined_regular p q h.regular g.regular, ?_, ?_⟩
  · intro c
    have v := g.interior c
    rw [← eq] at v
    filter_upwards [h.interior c, v] with x hx gx using joined_interior p q c x hx gx
  · have v := g.transmission
    rw [← eq] at v
    filter_upwards [h.transmission, v] with s hs gs
    rintro (i|i)
    · exact hs i
    · rw [shared_face _ _ eq]
      exact gs i

theorem joined_bulk (c : C) (x : X) :
    (p.join q).compression c x = p.compression c x + q.compression c x ∧
    (p.join q).drag c x = p.drag c x + q.drag c x ∧
    ∀ b, (p.join q).visc b c x = p.visc b c x + q.visc b c x := by
  refine ⟨?_,?_,fun b => ?_⟩
  · simp only [Flow.compression, Fintype.sum_sum_type, join_left, join_right]
  · simp only [Flow.drag, dragAt, workAt, Fintype.sum_sum_type, join_left, join_right]
    simp [Flow.join, add_div]
  · simp only [Flow.visc, loss, Fintype.sum_sum_type, join_left, join_right]
    rfl

theorem joined_surface (eq : p.geo = q.geo) (s : E) :
    (p.join q).press s = p.press s + q.press s ∧
    (p.join q).shock s = p.shock s + q.shock s ∧
    (p.join q).slip s = p.slip s + q.slip s := by
  simp only [Flow.press, Flow.shock, Flow.slip, Fintype.sum_sum_type, shared_face p q eq]
  exact ⟨rfl,rfl,rfl⟩

variable {φ : Scalar}

theorem joined_finite (eq : p.geo = q.geo) (h : FiniteHeat p φ) (g : FiniteHeat q φ) :
    FiniteHeat (p.join q) φ := by
  have body {u v w : C → Scalar} (l : p.geo.bulkOK φ u) (r : q.geo.bulkOK φ v)
      (hvw : ∀ c x, w c x = u c x + v c x) :
      (p.join q).geo.bulkOK φ w := by
    rw [← eq] at r
    intro c
    simpa only [hvw, add_mul] using (l c).add'' (r c)
  have surf {u v w : E → ℝ} (l : p.geo.areaOK φ u) (r : q.geo.areaOK φ v)
      (hvw : ∀ s, w s = u s + v s) :
      (p.join q).geo.areaOK φ w := by
    rw [← eq] at r
    unfold Geometry.areaOK at l r ⊢
    simpa only [hvw, add_mul] using l.add'' r
  exact ⟨body h.compression g.compression (fun c x => (joined_bulk p q c x).1),
    body h.drag g.drag (fun c x => (joined_bulk p q c x).2.1),
    fun b => body (h.visc b) (g.visc b) (fun c x => (joined_bulk p q c x).2.2 b),
    surf h.press g.press (fun s => (joined_surface p q eq s).1),
    surf h.shock g.shock (fun s => (joined_surface p q eq s).2.1),
    surf h.slip g.slip (fun s => (joined_surface p q eq s).2.2)⟩

theorem joined_admissible [Fintype C] (eq : p.geo = q.geo) (h : Admissible p φ)
    (g : Admissible q φ) : Admissible (p.join q) φ :=
  ⟨joined_solution p q eq h.localLaws g.localLaws,
    joined_compatible p q eq h.traces g.traces, h.test, joined_finite p q eq h.finite g.finite⟩

end Kasumi.General
#print axioms Kasumi.General.shared_face
#print axioms Kasumi.General.joined_regular
#print axioms Kasumi.General.joined_compatible
#print axioms Kasumi.General.join_left
#print axioms Kasumi.General.join_right
#print axioms Kasumi.General.joined_interior
#print axioms Kasumi.General.joined_solution
#print axioms Kasumi.General.joined_bulk
#print axioms Kasumi.General.joined_surface
#print axioms Kasumi.General.joined_finite
#print axioms Kasumi.General.joined_admissible
