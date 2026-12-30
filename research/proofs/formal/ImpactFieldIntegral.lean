import ImpactFieldSystem

/-! The same spatial and temporal partitions integrate the mechanical
currents, reversible bulk work, and each of the three bulk heat sources.
The gas fan is included even in the slab starting at its apex. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

/-- A local integral rule, additive on adjacent pieces. -/
structure PairIntegral (d : Setup) (b : Bool) (f : Mixture Bool → Scalar)
    (V : ℝ → ℝ → Ribbon → ℝ) : Prop where
  gas : ∀ {a e : ℝ} {R : Row}, R.valid a e →
    IntegrableOn (fun z => f (mirror (R.atPoint z)) z) (region a e R.west R.east) volume ∧
    bulk a e R.west R.east (fun z => f (mirror (R.atPoint z)) z) = V a e (.gas R)
  liquid : ∀ {a e l r}, Ordered a e l r → ∀ A u,
    IntegrableOn (f (bath d A u b)) (region a e l r) volume ∧
    bulk a e l r (f (bath d A u b)) = V a e (.liquid l r A u)
  solid : ∀ {a e l r}, Ordered a e l r → ∀ (A : Solid.Material) v, v < A.c →
    IntegrableOn (f (mirror (plate d A v b))) (region a e l r) volume ∧
    bulk a e l r (f (mirror (plate d A v b))) = V a e (.solid l r A v)
  join : ∀ a e L R c q, V a e (.join L R c q) = V a e L + V a e R

variable {d : Setup} {a e : ℝ} {T : Ribbon}
  {f : Mixture Bool → Scalar} {V : ℝ → ℝ → Ribbon → ℝ}

theorem sheet_ordered (h : Valid d a e T) (b i : Bool) :
    Ordered a e (sheet d b i T).west (sheet d b i T).east := by
  induction T with
  | gas R => exact Row.ordered h.1
  | liquid => exact h
  | solid => exact h.1
  | join L R c q ihl ihr =>
    rw [Valid] at h
    intro t ht
    have hl := ihl h.1 t ht
    rw [(h.2.2 b i).1] at hl
    exact hl.trans (ihr h.2.1 t ht)

theorem sheet_integral (h : Valid d a e T) (b : Bool) (hf : PairIntegral d b f V) :
    let R := sheet d b false T
    let u : Scalar := fun z => f (ribbonPair d b z T) z
    IntegrableOn u (region a e R.west R.east) volume ∧ bulk a e R.west R.east u = V a e T := by
  induction T with
  | gas R => exact hf.gas h.1
  | liquid l r A u => exact hf.liquid h A u
  | solid l r A v => exact hf.solid h.1 A v h.2
  | join L R c q ihl ihr =>
    rw [Valid] at h
    obtain ⟨hl,hr,hj⟩ := h
    obtain ⟨il,pl⟩ := ihl hl
    obtain ⟨ir,pr⟩ := ihr hr
    have ho := sheet_ordered hr b false
    rw [←(hj b false).1] at ir pr ho
    dsimp only
    rw [hf.join,←pl,←pr]
    refine Partition.merge_space (sheet_ordered hl b false) ho il ir ?_
    intro z
    rw [ribbonPair]
    split <;> rfl

variable (d) {S : Stack} (w : Window S) (b i : Bool)

theorem pair_integral (h : S.Oriented) (hn : Nonexpanding S) (hf : PairIntegral d b f V) :
    IntegrableOn (fun z => f (fieldPair d w b z) z) w.box volume ∧
    (∫ z in w.box, f (fieldPair d w b z) z) = timeline w V := by
  obtain ⟨l₀,r₀,l₁,r₁,l₂,r₂⟩ := sheet_ends d w b false
  obtain ⟨il,pl⟩ := sheet_integral (waiting_valid d w) b hf
  obtain ⟨im,pm⟩ := sheet_integral (crossing_valid d w) b hf
  obtain ⟨ir,pr⟩ := sheet_integral (coupled_valid d w h hn) b hf
  rw [l₀,r₀] at il pl
  rw [l₁,r₁] at im pm
  rw [l₂,r₂] at ir pr
  have ho (s t : ℝ) : Ordered s t (still w.left) (still w.right) := by
    intro z _
    rw [still_pos,still_pos]
    exact w.left_neg.le.trans (S.deep.le.trans w.right_gt.le)
  let k : Scalar := fun z => if z 0 ≤ 0 then f (ribbonPair d b z (waiting w)) z
    else f (ribbonPair d b z (crossing w)) z
  obtain ⟨it,pt⟩ := Partition.merge_time (k := k) w.early.le S.time_pos.le
    (ho _ _) (ho _ _) il im (fun _ => rfl)
  rw [timeline,←pl,←pm,←pr,←pt]
  refine Partition.merge_time (w.early.le.trans S.time_pos.le) w.late.le
    (ho _ _) (ho _ _) it ir ?_
  intro z
  unfold fieldPair k
  split_ifs <;> rfl

/-- The additional smooth cells have no reversible bulk work. Their dissipative
sources need not vanish, so they are not required to be gas panels. -/
def SmoothIntegral (g : Body → Scalar) :=
  ∀ {a e l r B}, Ordered a e l r → RegularFlux B → (∀ z, reversible B z = 0) →
    IntegrableOn (g B) (region a e l r) volume

theorem field_integral {g : Body → Scalar} (h : S.Oriented) (hn : Nonexpanding S)
    (hg : LocalIntegral g) (hs : SmoothIntegral g) :
    IntegrableOn (fun z => g (field d w b i z) z) w.box volume ∧
    (∫ z in w.box, g (field d w b i z) z) =
      timeline w (fun a e T => (sheet d b i T).addUp g a e) := by
  simp only [←field_phase]
  refine pair_integral d w b (f := fun m => g (m.phase i)) h hn ?_
  exact ⟨fun hR => Row.integral hR hg,
    fun ho A u => ⟨hs ho (wet_smooth d A u b i) (wet_work d A u b i),rfl⟩,
    fun ho A v _ => ⟨hs ho (plate_smooth d A v b) (plate_work d A v b),rfl⟩,
    fun _ _ _ _ _ _ => rfl⟩

def flux (j : Channel) : Current := fun k z => j.flow (field d w b i z) k z

theorem field_work (j : Channel) {φ : Scalar} (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ContDiff ℝ 1 φ) :
    IntegrableOn (Wedge.work φ (flux d w b i j)) w.box volume ∧
    (∫ z in w.box, Wedge.work φ (flux d w b i j) z) =
      timeline w (fun a e T => (sheet d b i T).weak a e j φ) :=
  field_integral d w b i (g := fun B => Wedge.work φ (j.flow B)) h hn
    (fun p => (p.integrable j hp).1)
    (fun ho hr _ => (regular_chart hr j).work_integrable ho hp)

theorem field_dilation {φ : Scalar} (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ContDiff ℝ 1 φ) :
    IntegrableOn (fun z => φ z * reversible (field d w b i z) z) w.box volume ∧
    (∫ z in w.box, φ z * reversible (field d w b i z) z) =
      timeline w (fun a e T => (sheet d b i T).compression a e φ) := by
  refine field_integral d w b i (g := fun B z => φ z * reversible B z) h hn
    (fun p => (p.integrable .caloric hp).2) ?_
  intro a e l r B _ _ hw
  simp only [hw,mul_zero]
  exact integrable_zero _ _ _

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.sheet_ordered
#print axioms Kasumi.Impact.Film.sheet_integral
#print axioms Kasumi.Impact.Film.pair_integral
#print axioms Kasumi.Impact.Film.field_integral
#print axioms Kasumi.Impact.Film.field_work
#print axioms Kasumi.Impact.Film.field_dilation
