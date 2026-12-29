import ImpactBody
import ImpactStreamStrip

/-! Mass on a physical space-time wedge. A test may have arbitrary
values on the boundary. The zero extensions retain the same convention
on moving faces as the Eulerian state selector. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def materialMass (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (m : Matter) :
    Current := fun k z => if S.material z = m then mass (field d w b i z) k z else 0

def massWork (ψ : Scalar) (R : Row) : Scalar :=
  fun z => Wedge.work ψ (mass (R.atPoint z)) z

def massTrace (ψ : Scalar) (a e : ℝ) (R : Row) :=
  R.sectionAt .density ψ e - R.sectionAt .density ψ a + R.outward a e .density ψ

structure MassIntegral (a e : ℝ) (l r : Line) (f : Scalar) (v : ℝ) : Prop where
  ordered : Ordered a e l r
  integrable : IntegrableOn f (region a e l r) volume
  integral : bulk a e l r f = v

variable {a t e : ℝ} {l m r : Line} {f g : Scalar} {u v : ℝ}

theorem mass_left (p : MassIntegral a e l m f u) (hr : Ordered a e m r) :
    MassIntegral a e l r (Entropy.beside m f 0) u := by
  obtain ⟨hi,he⟩ := Partition.merge_space (k := Entropy.beside m f 0) p.ordered hr
    p.integrable (g := 0) integrableOn_zero (fun _ => rfl)
  refine ⟨fun z hz => (p.ordered _ hz).trans (hr _ hz),hi,?_⟩
  rw [he,p.integral]
  simp [bulk]

theorem mass_right (hl : Ordered a e l m) (p : MassIntegral a e m r f u) :
    MassIntegral a e l r (Entropy.beside m 0 f) u := by
  obtain ⟨hi,he⟩ := Partition.merge_space (k := Entropy.beside m 0 f) hl p.ordered
    (f := 0) integrableOn_zero p.integrable (fun _ => rfl)
  refine ⟨fun z hz => (hl _ hz).trans (p.ordered _ hz),hi,?_⟩
  rw [he,p.integral]
  simp [bulk]

theorem mass_append (p : MassIntegral a t l r f u) (q : MassIntegral t e l r g v)
    (ha : a ≤ t) (he : t ≤ e) :
    MassIntegral a e l r (Entropy.across t f g) (u+v) := by
  obtain ⟨hi,hv⟩ := Partition.merge_time (k := Entropy.across t f g) ha he p.ordered q.ordered
    p.integrable q.integrable (fun _ => rfl)
  refine ⟨?_,hi,hv.trans (congrArg₂ (· + ·) p.integral q.integral)⟩
  intro s hs
  rcases le_total s t with h|h
  · exact p.ordered s ⟨hs.1,h⟩
  exact q.ordered s ⟨h,hs.2⟩

variable {d : Setup} {T : Ribbon} (b i : Bool) {ψ : Scalar}

theorem ribbon_mass_work (h : Valid d a e T) (hp : ContDiff ℝ 1 ψ) :
    let R := sheet d b i T
    IntegrableOn (massWork ψ R) (region a e R.west R.east) volume ∧
      bulk a e R.west R.east (massWork ψ R) = R.weak a e .density ψ := by
  induction T with
  | gas R =>
    exact Row.integral (f := fun B => Wedge.work ψ (mass B)) h.1
      (fun p => (p.integrable .density hp).1)
  | liquid l r A u =>
    exact ⟨(regular_chart (wet_smooth d A u b i) .density).work_integrable h hp,rfl⟩
  | solid l r A v =>
    exact ⟨(regular_chart (plate_smooth d A v b) .density).work_integrable h.1 hp,rfl⟩
  | join L R c q ihl ihr =>
    rw [Valid] at h
    obtain ⟨hl,hr,hj⟩ := h
    obtain ⟨il,pl⟩ := ihl hl
    obtain ⟨ir,pr⟩ := ihr hr
    have ho := sheet_ordered hr b i
    rw [←(hj b i).1] at ir pr ho
    dsimp only
    change _ ∧ _ = (sheet d b i L).weak a e .density ψ + (sheet d b i R).weak a e .density ψ
    rw [←pl,←pr]
    refine Partition.merge_space (sheet_ordered hl b i) ho il ir ?_
    intro z
    simp only [massWork,sheet,Row.atPoint]
    split <;> rfl

theorem ribbon_mass_source (h : Valid d a e T) (ψ : Scalar) :
    (sheet d b i T).addUp (rowSource .density ψ) a e = 0 := by
  induction T with
  | gas R =>
    change R.addUp _ _ _ = _
    rw [gas_rate .density h.1,show Channel.density.weight = 0 from rfl,zero_mul]
  | liquid l r A u =>
    simp [sheet,Row.addUp,Row.volume,rowSource,Channel.flow,wet_continuity,bulk]
  | solid l r A v =>
    simp [sheet,Row.addUp,Row.volume,rowSource,Channel.flow,plate_continuity,bulk]
  | join L R c q ihl ihr =>
    rw [Valid] at h
    change (sheet d b i L).addUp _ a e + (sheet d b i R).addUp _ a e = _
    rw [ihl h.1,ihr h.2.1,add_zero]

theorem ribbon_mass (ha : a < e) (h : Valid d a e T) (hp : ContDiff ℝ 1 ψ) :
    let R := sheet d b i T
    MassIntegral a e R.west R.east (massWork ψ R) (massTrace ψ a e R) := by
  obtain ⟨hi,he⟩ := ribbon_mass_work b i h hp
  refine ⟨sheet_ordered h b i,hi,he.trans ?_⟩
  have hk := stream_net .density ha h b i hp
  dsimp only [net] at hk
  rw [ribbon_mass_source b i h ψ,show Channel.density.weight = 0 from rfl,zero_mul,add_zero] at hk
  exact (sub_eq_zero.mp hk).symm

theorem mass_test_slot (C : Current) (k : Slot) :
    Wedge.work (fun z => z k) C = C k := by
  funext z
  have he (j : Slot) : dx j (fun z => z k) z = basis j k :=
    (along ((contDiff_apply ℝ ℝ k : ContDiff ℝ 1 _).differentiable le_rfl z) j).unique
      (film_coord z j k)
  simp [Wedge.work,he,basis,Pi.single_apply]

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.mass_left
#print axioms Kasumi.Impact.Solution.mass_right
#print axioms Kasumi.Impact.Solution.mass_append
#print axioms Kasumi.Impact.Solution.ribbon_mass_work
#print axioms Kasumi.Impact.Solution.ribbon_mass_source
#print axioms Kasumi.Impact.Solution.ribbon_mass
#print axioms Kasumi.Impact.Solution.mass_test_slot
