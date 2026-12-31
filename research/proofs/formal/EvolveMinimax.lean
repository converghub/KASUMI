import EvolveIdentification

/-! The estimator takes only the restrictions of the observed field.
It preserves the component sum. The minimax criterion concerns all
three specific thermal energies at every point of the closed box. -/
noncomputable section
namespace Kasumi.Evolve
open Set Coupled General General.Thermal

def readGas (S : Set X) (p : State) (s : S) := gas p s

def possibilities (S : Set X) (y : S → ℝ) (x : X) :=
  {z | ∃ p : State, Problem p ∧ readGas S p = y ∧ gas p x = z}

def midGas (S : Set X) (y : S → ℝ) (x : X) :=
  (sSup (possibilities S y x) + sInf (possibilities S y x)) / 2

def estimate (S : Set X) (y : S → ℝ) (i : Axis) (x : X) :=
  base i + direction i * (midGas S y x - 1)

variable {S : Set X} {p q : State} {x : X}

theorem readings_iff : readGas S p = readGas S q ↔ agree S p q :=
  ⟨fun h z hz => congrFun h ⟨z,hz⟩, fun h => funext fun z => h z.property⟩

theorem total_estimate (S : Set X) (y : S → ℝ) (x : X) :
    ∑ i, estimate S y i x = 6 := by
  simp [estimate, base, direction, Fin.sum_univ_three]
  ring

theorem mid_bound {r : ℝ} (hr : 0 ≤ r) (hS : S ⊆ box) (hx : x ∈ box)
    (hc : DelayBound S x (2 * r)) (hp : Problem p) :
    |midGas S (readGas S p) x - gas p x| ≤ r := by
  let D := possibilities S (readGas S p) x
  have h : gas p x ∈ D := ⟨p,hp,rfl,rfl⟩
  have lim (z u : ℝ) (hz : z ∈ D) (hu : u ∈ D) : z - u ≤ 2 * r := by
    obtain ⟨v,hv,ev,rfl⟩ := hz
    obtain ⟨w,hw,ew,rfl⟩ := hu
    exact (diameter hS hx (by positivity : 0 ≤ 2*r)).mpr hc v w hv hw
      (readings_iff.mp (ev.trans ew.symm))
  have hi : BddAbove D := ⟨2 * r + gas p x,fun z hz => sub_le_iff_le_add.mp (lim _ _ hz h)⟩
  have lo : BddBelow D := ⟨gas p x - 2 * r,fun z hz => by linarith only [lim _ _ h hz]⟩
  have gap : sSup D ≤ 2 * r + sInf D := by
    apply csSup_le ⟨_,h⟩
    intro z hz
    rw [← sub_le_iff_le_add']
    exact le_csInf ⟨_,h⟩ fun u hu => by linarith only [lim z u hz hu]
  change |(sSup D + sInf D) / 2 - gas p x| ≤ r
  rw [abs_le]
  constructor <;> linarith only [gap, le_csSup hi h, csInf_le lo h]

theorem estimate_bound {r : ℝ} (hr : 0 ≤ r) (hS : S ⊆ box) (hx : x ∈ box)
    (hc : DelayBound S x (2 * r)) (hp : Problem p) (i : Axis) :
    |estimate S (readGas S p) i x - (p.field () i).e x| ≤ r := by
  rw [energy_form p hp x hx i]
  have e := mid_bound hr hS hx hc hp
  change |base i + direction i * (midGas S (readGas S p) x - 1) -
    (base i + direction i * (gas p x - 1))| ≤ r
  fin_cases i
  · simpa [direction] using e
  · simpa [direction, abs_sub_comm] using e
  · simpa [direction] using hr

theorem minimax (hS : S ⊆ box) {r : Scalar} (hr : ∀ x ∈ box, 0 ≤ r x) :
    (∃ f : (S → ℝ) → Axis → Scalar, ∀ p, Problem p → ∀ i, ∀ x ∈ box,
      |f (readGas S p) i x - (p.field () i).e x| ≤ r x) ↔
    ∀ x ∈ box, DelayBound S x (2 * r x) := by
  constructor
  · rintro ⟨f,hf⟩ x hx
    apply (diameter hS hx (mul_nonneg (by norm_num) (hr x hx))).mp
    intro u v hu hv e
    have a := (abs_le.mp (hf u hu 0 x hx)).1
    have b := (abs_le.mp (hf v hv 0 x hx)).2
    rw [readings_iff.mpr e] at a
    unfold gas
    linarith only [a,b]
  · exact fun h => ⟨estimate S,fun _ hp i x hx => estimate_bound (hr x hx) hS hx (h x hx) hp i⟩

end Kasumi.Evolve
#print axioms Kasumi.Evolve.readings_iff
#print axioms Kasumi.Evolve.total_estimate
#print axioms Kasumi.Evolve.mid_bound
#print axioms Kasumi.Evolve.estimate_bound
#print axioms Kasumi.Evolve.minimax
