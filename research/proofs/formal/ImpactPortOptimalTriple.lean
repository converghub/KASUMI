import ImpactPortLocal

/-! Physical attainability of the signed three-output noise bounds. Perturbations leave both thermal readings fixed. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

def increments (a b : ℝ) (m n j : ℕ) (s : Case r f c v T) :=
  observe s.val.1 T a b m n j

def errors (a b : ℝ) (m n j : ℕ) (s : Case r f c v T) :=
  triple (answer f v a b m n j s)

def inverse3 (h : ℝ) (n j : ℕ) : Triple →ₗ[ℝ] Triple where
  toFun y i := value (rows h n j i) y
  map_add' := by
    intros; ext i
    simp [value,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intros; ext i
    simp [value,Finset.mul_sum,mul_left_comm]

theorem acts3 {h : ℝ} (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) (y : Triple) :
    inverse3 h n j y = infer h n j y :=
  funext fun i => (by_rows hh hn hj y i).symm

theorem margin3 (h : ℝ) (n j : ℕ) (d : Triple) (i : Fin 3) :
    margin (inverse3 h n j) d i = cost (rows h n j i) d := by
  refine Finset.sum_congr rfl (fun k _ => ?_)
  change |value (rows h n j i) (Pi.basisFun ℝ (Fin 3) k)| * _ = _
  simp [value,Pi.basisFun_apply,Pi.single_apply,ite_mul,mul_ite]

def replace3 (y : Heat) (z : Triple) : Heat := ![y 0,y 1,z 0,z 1,z 2]

theorem replace3_le {y : Heat} {z : Triple} {δ : ℝ} (hd : 0 ≤ δ)
    (hz : ∀ k, |z k-side y k| ≤ δ) (i : Fin 5) :
    |replace3 y z i-y i| ≤ δ := by
  fin_cases i
  · simpa [replace3]
  · simpa [replace3]
  exact hz 0
  exact hz 1
  exact hz 2

theorem prediction3 (hT : 0 < T) (hb : Band c a b) (hm : 0 < m) (hn : 0 < n)
    (hj : 0 < j) (s : Case r f c v T) :
    inverse3 (meshStep T n) n j (increments f v a b m n j s) =
      errors f v a b m n j s := by
  rw [acts3 (h:=meshStep T n) (div_pos hT (Nat.cast_pos.mpr hn)) hn hj]
  have hx := s.property.admissible
  exact separate _ v hx.fixed hb hT (hx.duration.le.trans (min_le_left _ _)) hm hn hj

theorem optimal_three (hr : InteriorRun r c T) (hb : Band c a b)
    (hm : 0 < m) (hn : 0 < n) (hj : 0 < j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : Triple, 0 ≤ d → (∀ i, d i ≤ δ) → ∀ B,
      (∃ F, risk (increments (r:=r) (c:=c) (T:=T) f v a b m n j)
        (errors f v a b m n j) d F B) ↔
          ∀ i, cost (rows (meshStep T n) n j i) d ≤ B i := by
  obtain ⟨δ,hδ,he⟩ := feasible_box f v zero_lt_one hr hb hm hn hj
  refine ⟨δ,hδ,fun d hd hk B => ?_⟩
  rw [sharp_box _ d (prediction3 f v hr.start hb hm hn hj)
    (y:=observe r T a b m n j) ?_ hd B]
  · exact forall_congr' fun i => by rw [margin3]
  intro z hz
  let y := device zero_lt_one r f c v T a b m n j
  obtain ⟨s,hs⟩ := he (replace3 y z) (replace3_le hδ.le (fun k => (hz k).trans (hk k)))
  refine ⟨s,funext fun i => ?_⟩
  fin_cases i
  exact congrFun hs 2
  exact congrFun hs 3
  exact congrFun hs 4

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.acts3
#print axioms Kasumi.Impact.Port.margin3
#print axioms Kasumi.Impact.Port.replace3_le
#print axioms Kasumi.Impact.Port.prediction3
#print axioms Kasumi.Impact.Port.optimal_three
