import CaseForceFamily

/-! Point estimates do not have to be reported independently. In particular,
a user can choose a new contrast after seeing the mesh or the solve. -/
noncomputable section
namespace Kasumi.CaseForce
open Kasumi.PressureWork Kasumi.WallLedger
variable {V E I : Type*} [Fintype V] [Fintype E] (g : Mesh V E)

def group (s : Finset I) (f : I → Reading E) (c : I → ℝ) : Reading E :=
  ⟨∑ i ∈ s, c i * (f i).value,∑ i ∈ s, c i * (f i).base, ∑ i ∈ s, c i • (f i).response⟩

theorem arbitrary (s : Finset I) (f : I → Reading E) (c : I → ℝ) (h : Vec E)
    (hf : ∀ i ∈ s, consistent g h (f i)) : consistent g h (group s f c) := by
  unfold consistent at *
  simp only [group,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hf i hi,map_smul,smul_eq_mul,mul_add]

theorem interval {h : Vec E} {f : Reading E} (hf : consistent g h f)
    (lo hi plo phi H A width : ℝ)
    (hl : lo ≤ f.base) (hu : f.base ≤ hi)
    (hpl : plo ≤ bil (R g) h f.response) (hpu : bil (R g) h f.response ≤ phi)
    (hH : sqN (R g) h ≤ H) (hA : sqN (R g) f.response ≤ A)
    (hn : 0 ≤ width) (hw : H*A ≤ width^2) :
    2*lo+plo-width ≤ 2*f.value ∧ 2*f.value ≤ 2*hi+phi+width := by
  have nn : ∀ e, 0 ≤ R g e := fun e => (R_pos g e).le
  have hh := (enclose g hf).trans ((mul_le_mul hH hA
    (sq_nonnegative _ nn) ((sq_nonnegative _ nn).trans hH)).trans hw)
  have h1 := le_of_sq_le_sq hh hn
  have h2 := le_of_sq_le_sq ((neg_sq _).trans_le hh) hn
  constructor <;> linarith only [hl,hu,hpl,hpu,h1,h2]

def evaluate (w h : Vec E) (S : Split w) (r : Reading E) :=
  r.base + bil w (S.L h) r.response

theorem extremum (w h : Vec E) (hpos : ∀ e, 0 < w e)
    (s : Finset I) (f : I → Reading E) (c : I → ℝ) (t : ℝ)
    (ht : t^2 = sqN w h * sqN w (group s f c).response) :
    ∃ S : Split w, 2*((∑ i ∈ s, c i * evaluate w h S (f i))-(group s f c).base) -
      bil w h (group s f c).response = t := by
  obtain ⟨S,hS⟩ := reaches_bound w h _ hpos ht
  refine ⟨S,?_⟩
  have hz : (∑ i ∈ s, c i * evaluate w h S (f i)) =
      (group s f c).base + bil w (S.L h) (group s f c).response := by
    simp only [group,evaluate,map_sum,map_smul,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  rw [hz,add_sub_cancel_left,hS]

theorem exact_contrast {r : Reading E} {h : Vec E} (hf : consistent g h r)
    (hz : r.response=0) : r.value=r.base := by rw [hf,hz,map_zero,add_zero]

end Kasumi.CaseForce
#print axioms Kasumi.CaseForce.arbitrary
#print axioms Kasumi.CaseForce.interval
#print axioms Kasumi.CaseForce.extremum
#print axioms Kasumi.CaseForce.exact_contrast
