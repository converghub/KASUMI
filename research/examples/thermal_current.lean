import GeneralConservative

/-! A freedom of the unclosed thermal equations. A solenoidal addition
to each constituent's space-time energy current preserves the conservative
and dissipative laws when the addition vanishes on the faces. No equation
of state in the bulk or constitutive heat-flux law is imposed here. -/
noncomputable section
namespace Kasumi.General.ThermalCurrent
open Coupled MeasureTheory Finset

variable {C E I : Type*} [MeasurableSpace E] {p : Flow C E I} {J : C → I → Current}

def change (b : Bulk.Field) (j : Current) : Bulk.Field :=
  { b with
    e := fun x => b.e x + j 0 x / b.ρ x
    q := fun x i => b.q x i + j i.succ x - (j 0 x) * b.v x i }

def shift (p : Flow C E I) (J : C → I → Current) : Flow C E I :=
  { p with field := fun c i => change (p.field c i) (J c i) }

theorem same_data {c : C} {i : I} {x : X} (hz : ∀ k, J c i k x = 0) :
    ((shift p J).field c i).e x = (p.field c i).e x ∧
    ((shift p J).field c i).q x = (p.field c i).q x := by
  simp [shift, change, hz]

theorem trace_eq {b : Bulk.Field} {j : Current} {x : X}
    (hz : ∀ k, j k x = 0) (s : ℝ) :
    traceAt (change b j) x s = traceAt b x s := by
  simp [traceAt, change, hz]
  rfl

theorem face_eq (hf : ∀ s c i k, J c i k (p.geo.point s) = 0) (s : E) (i : I) :
    (shift p J).face s i = p.face s i := by
  simp only [Flow.face, shift, trace_eq (hf s _ _)]

theorem compatible (J : C → I → Current) (hp : Compatible p) : Compatible (shift p J) :=
  ⟨hp.columns, hp.matrix⟩

variable {b : Bulk.Field} {j : Current}

theorem thermal (hρ : ∀ x, b.ρ x = 0 → j 0 x = 0) :
    (change b j).thermal = b.thermal + j := by
  funext k x
  have h : b.ρ x * (j 0 x / b.ρ x) = j 0 x := by
    by_cases e : b.ρ x = 0
    · simp [hρ x e]
    · field_simp
  cases k using Fin.cases with
  | zero => simp [Bulk.Field.thermal, change, Bulk.Field.mass, mul_add, h]
  | succ l =>
    simp [Bulk.Field.thermal, change, Bulk.Field.mass]
    linear_combination b.v x l * h

theorem total (hρ : ∀ x, b.ρ x = 0 → j 0 x = 0) :
    (change b j).total = b.total + j := by
  funext k x
  simp only [Bulk.Field.total, thermal hρ, Pi.add_apply]
  rw [add_right_comm (b.thermal k x) (j k x), add_right_comm _ (j k x)]
  rfl

theorem regular (hp : RegularCurrents p)
    (hρ : ∀ c i x, (p.field c i).ρ x = 0 → J c i 0 x = 0)
    (hs : ∀ c i k, ContDiff ℝ 1 (J c i k)) : RegularCurrents (shift p J) := by
  refine ⟨hp.mass, hp.momentum, ?_, ?_, hp.piola, hp.evolution⟩
  · intro i c k
    simp only [Flow.current, shift, total (hρ c i), Pi.add_apply]
    exact (hp.energy i c k).add (hs c i k)
  · intro i c k
    simp only [Flow.current, shift, thermal (hρ c i), Pi.add_apply]
    exact (hp.thermal i c k).add (hs c i k)

theorem add_divergence {f g : Current} {x : X}
    (hf : ∀ k, DifferentiableAt ℝ (f k) x)
    (hg : ∀ k, DifferentiableAt ℝ (g k) x) :
    divergence (f + g) x = divergence f x + divergence g x := by
  simp only [divergence, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  change fderiv ℝ (fun y => f k y + g k y) x (basis k) = _ + _
  rw [((hf k).hasFDerivAt.add (hg k).hasFDerivAt).fderiv]
  rfl

variable [Fintype I]

theorem interior {c : C} {x : X} (hp : RegularCurrents p) (h : Interior p c x)
    (hρ : ∀ c i x, (p.field c i).ρ x = 0 → J c i 0 x = 0)
    (hs : ∀ c i k, ContDiff ℝ 1 (J c i k))
    (hd : ∀ c i, ∀ x, divergence (J c i) x = 0) :
    Interior (shift p J) c x := by
  refine ⟨?_, h.viscosity, h.reaction, h.dissipate, h.energy⟩
  intro i
  have a := h.laws i
  have b := a.regular
  refine ⟨⟨b.potential, b.velocity, b.deform, b.m, b.p, ?_⟩,
    a.density, a.mass, a.momentum, ?_, a.piola, a.evolution⟩
  · exact fun k => ((regular hp hρ hs).thermal i c k).differentiable le_rfl _
  · change divergence (change (p.field c i) (J c i)).total x = p.input c x i
    rw [total (hρ c i), add_divergence (f := (p.field c i).total)
      (fun k => (hp.energy i c k).differentiable le_rfl x)
      (fun k => (hs c i k).differentiable le_rfl x), hd, add_zero]
    exact a.energy

variable [Fintype C]

theorem solution (hp : Solution p)
    (hρ : ∀ c i x, (p.field c i).ρ x = 0 → J c i 0 x = 0)
    (hs : ∀ c i k, ContDiff ℝ 1 (J c i k))
    (hd : ∀ c i, ∀ x, divergence (J c i) x = 0)
    (hf : ∀ s c i k, J c i k (p.geo.point s) = 0) :
    Solution (shift p J) := by
  refine ⟨hp.geometry, hp.cover, regular hp.regular hρ hs, ?_, ?_⟩
  · intro c
    filter_upwards [hp.interior c] with x hx using interior hp.regular hx hρ hs hd
  · filter_upwards [hp.transmission] with s hs i
    rw [face_eq hf]
    exact hs i

/-- No cancellation across constituents is required for the physical heat rows. -/
theorem five (hf : ∀ s c i k, J c i k (p.geo.point s) = 0)
    (φ : Scalar) (d : Readouts) (j : Fin 8) (hj : physical j) :
    (shift p J).eight φ d j = p.eight φ d j := by
  have sh : (shift p J).shock = p.shock := by funext s; simp only [Flow.shock, face_eq hf]
  have sl : (shift p J).slip = p.slip := by funext s; simp only [Flow.slip, face_eq hf]
  fin_cases j <;> simp +decide [physical, Flow.eight, sh, sl] at hj ⊢ <;> rfl

/-- Opposite perturbations on two phases can even preserve the aggregate
thermal current, and thus every entry of the eight-term budget. -/
theorem eight (hρ : ∀ c i x, (p.field c i).ρ x = 0 → J c i 0 x = 0)
    (hf : ∀ s c i k, J c i k (p.geo.point s) = 0)
    (hc : ∀ c k x, ∑ i, J c i k x = 0) (φ : Scalar) (d : Readouts) :
    (shift p J).sumCurrent Bulk.Field.thermal = p.sumCurrent Bulk.Field.thermal ∧
    (shift p J).sumCurrent Bulk.Field.total = p.sumCurrent Bulk.Field.total ∧
    (shift p J).eight φ d = p.eight φ d := by
  have h : (shift p J).sumCurrent Bulk.Field.thermal = p.sumCurrent Bulk.Field.thermal := by
    funext c k x
    simp only [Flow.sumCurrent, shift, thermal (hρ c _), Pi.add_apply, sum_add_distrib, hc, add_zero]
  refine ⟨h, ?_, ?_⟩
  · funext c k x
    simp only [Flow.sumCurrent, shift, total (hρ c _), Pi.add_apply, sum_add_distrib, hc, add_zero]
  · have hg : (shift p J).growth φ = p.growth φ := by
      unfold Flow.growth Flow.term
      rw [h]
      rfl
    funext i
    by_cases hi : physical i
    · exact five hf φ d i hi
    · fin_cases i <;> simp +decide [physical, Flow.eight, hg] at hi ⊢

omit [Fintype I] [Fintype C] in
theorem scale_divergence (a : ℝ) {f : Current} (x : X)
    (h : ∀ k, ContDiff ℝ 1 (f k)) :
    divergence (a • f) x = a * divergence f x := by
  rw [divergence, divergence, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change fderiv ℝ (fun y => a • f k y) x (basis k) = _
  rw [(((h k).differentiable le_rfl x).hasFDerivAt.const_smul a).fderiv]
  rfl

theorem scale_solution (hp : Solution p)
    (hρ : ∀ c i x, (p.field c i).ρ x = 0 → J c i 0 x = 0)
    (hs : ∀ c i k, ContDiff ℝ 1 (J c i k))
    (hd : ∀ c i, ∀ x, divergence (J c i) x = 0)
    (hf : ∀ s c i k, J c i k (p.geo.point s) = 0) (a : ℝ) :
    Solution (shift p (a • J)) := by
  refine solution hp ?_ ?_ ?_ ?_
  · intro c i x hx
    simp [hρ c i x hx]
  · exact fun c i k => contDiff_const.mul (hs c i k)
  · intro c i x
    change divergence (a • J c i) x = 0
    rw [scale_divergence a x (hs c i), hd, mul_zero]
  · intro s c i k
    simp [hf]

/-- At any point where the temporal perturbation is nonzero, the bulk laws
alone allow *every* prescribed value of specific energy. In particular, no
finite pointwise bound follows from the traces and five heat rows alone.
Positivity of specific energy or an extra constitutive relation could restrict
the scaling and is not part of the definition of Solution. -/
theorem prescribe (hp : Solution p)
    (hρ : ∀ c i x, (p.field c i).ρ x = 0 → J c i 0 x = 0)
    (hs : ∀ c i k, ContDiff ℝ 1 (J c i k))
    (hd : ∀ c i, ∀ x, divergence (J c i) x = 0)
    (hf : ∀ s c i k, J c i k (p.geo.point s) = 0)
    {c : C} {i : I} {x : X} (hj : J c i 0 x ≠ 0) (target : ℝ) :
    ∃ a : ℝ, let q := shift p (a • J)
      Solution q ∧ (Compatible p → Compatible q) ∧
      (∀ s l, q.face s l = p.face s l) ∧
      (∀ b l y, (∀ k, J b l k y = 0) →
        (q.field b l).e y = (p.field b l).e y ∧ (q.field b l).q y = (p.field b l).q y) ∧
      (∀ φ d j, physical j → q.eight φ d j = p.eight φ d j) ∧
      ((∀ b k y, ∑ l, J b l k y = 0) → ∀ φ d, q.eight φ d = p.eight φ d) ∧
      (q.field c i).e x = target := by
  let a := (target - (p.field c i).e x) * (p.field c i).ρ x / J c i 0 x
  have ha (s : E) (b : C) (l : I) (k : Slot) : (a • J) b l k (p.geo.point s) = 0 := by
    simp [hf]
  refine ⟨a, scale_solution hp hρ hs hd hf a, compatible _, face_eq ha, ?_, five ha, ?_, ?_⟩
  · intro b l y h
    exact same_data (fun k => by simp [h])
  · intro hc φ d
    exact (eight (fun b l y hy => by simp [hρ b l y hy]) ha
      (fun b k y => by simp [← mul_sum, hc]) φ d).2.2
  · have hn : (p.field c i).ρ x ≠ 0 := fun h => hj (hρ c i x h)
    simp only [shift, change, Pi.smul_apply, smul_eq_mul, a]
    field_simp

end Kasumi.General.ThermalCurrent
#print axioms Kasumi.General.ThermalCurrent.same_data
#print axioms Kasumi.General.ThermalCurrent.trace_eq
#print axioms Kasumi.General.ThermalCurrent.face_eq
#print axioms Kasumi.General.ThermalCurrent.compatible
#print axioms Kasumi.General.ThermalCurrent.thermal
#print axioms Kasumi.General.ThermalCurrent.total
#print axioms Kasumi.General.ThermalCurrent.regular
#print axioms Kasumi.General.ThermalCurrent.add_divergence
#print axioms Kasumi.General.ThermalCurrent.interior
#print axioms Kasumi.General.ThermalCurrent.solution
#print axioms Kasumi.General.ThermalCurrent.five
#print axioms Kasumi.General.ThermalCurrent.eight
#print axioms Kasumi.General.ThermalCurrent.scale_divergence
#print axioms Kasumi.General.ThermalCurrent.scale_solution
#print axioms Kasumi.General.ThermalCurrent.prescribe
