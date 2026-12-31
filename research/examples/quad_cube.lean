import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform midpoint cubature in the sup norm. Arbitrary dimension,
local and global error certificates, and rational evaluation and counts. -/
noncomputable section

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal


/-! Midpoint cubes with exact tie-breaking. Each coordinate interval is open on
the left and closed on the right. The whole box differs from the closed sup
ball only on a null set, in dimension zero as well as positive dimensions. -/

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Tile (n N : ℕ) := Fin n → Fin N

def step (R : ℝ) (N : ℕ) := 2 * R / N
def edge (R : ℝ) (N k : ℕ) := -R + k * step R N
def box (n : ℕ) (R : ℝ) : Set (Space n) := univ.pi (fun _ => Ioc (-R) R)

variable {R : ℝ} {n N : ℕ}

def strip (R : ℝ) (j : Fin N) := Ioc (edge R N j) (edge R N (j.val + 1))
def cell (R : ℝ) (j : Tile n N) : Set (Space n) := univ.pi (fun i => strip R (j i))
def center (R : ℝ) (j : Tile n N) : Space n :=
  fun i => edge R N (j i) + R / N
def weight (n N : ℕ) (R : ℝ) := step R N ^ n

theorem step_pos (hr : 0 < R) (hn : 0 < N) : 0 < step R N :=
  div_pos (by positivity) (by positivity)

theorem edge_zero (R : ℝ) (N : ℕ) : edge R N 0 = -R := by simp [edge]

theorem edge_last (R : ℝ) (hn : 0 < N) : edge R N N = R := by
  have p : (0:ℝ) < N := by positivity
  unfold edge step
  field_simp
  ring

theorem edge_succ (R : ℝ) (N k : ℕ) :
    edge R N (k+1) = edge R N k + step R N := by
  simp only [edge,Nat.cast_add,Nat.cast_one]
  ring

theorem edge_mono (hr : 0 < R) (hn : 0 < N) : StrictMono (edge R N) := by
  intro i j h
  exact add_lt_add_left (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (step_pos hr hn)) _

theorem strip_mem {x : ℝ} (hr : 0 < R) (hn : 0 < N) (hx : x ∈ Ioc (-R) R) :
    ∃ j : Fin N, x ∈ strip R j := by
  let v := (x+R)/step R N
  have hs := step_pos hr hn
  have hv : 0 < v := div_pos (by linarith only [hx.1]) hs
  have bound : ⌈v⌉₊ ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hs).mpr (by
    have h := edge_last R hn
    unfold edge at h
    linarith only [h,hx.2]))
  have p := Nat.ceil_pos.mpr hv
  let j : Fin N := ⟨⌈v⌉₊.pred,(Nat.pred_lt p.ne').trans_le bound⟩
  have lt := (lt_div_iff₀ hs).mp (Nat.lt_ceil.mp (Nat.pred_lt p.ne'))
  have le := (div_le_iff₀ hs).mp (Nat.le_ceil v)
  refine ⟨j,?_,?_⟩
  · change -R + (⌈v⌉₊.pred:ℝ) * step R N < x
    linarith
  · change x ≤ edge R N ⌈v⌉₊.pred.succ
    rw [Nat.succ_pred_eq_of_pos p,edge]
    linarith

theorem strip_index {x : ℝ} {j k : Fin N} (hr : 0 < R)
    (hx : x ∈ strip R j) (hy : x ∈ strip R k) : j = k := by
  have em := (edge_mono hr (Nat.zero_le _ |>.trans_lt j.isLt)).monotone
  apply Fin.ext
  rcases lt_trichotomy j.val k.val with h|h|h
  · exact (not_lt_of_ge (hx.2.trans (em h)) hy.1).elim
  · exact h
  exact (not_lt_of_ge (hy.2.trans (em h)) hx.1).elim

theorem strip_sub (hr : 0 < R) (j : Fin N) : strip R j ⊆ Ioc (-R) R := by
  intro x hx
  have hn : 0 < N := (Nat.zero_le _).trans_lt j.isLt
  have m := (edge_mono hr hn).monotone
  exact ⟨(edge_zero R N).symm.trans_le (m (Nat.zero_le j.val)) |>.trans_lt hx.1,
    hx.2.trans ((m j.isLt).trans_eq (edge_last R hn))⟩

theorem cell_subset (hr : 0 < R) (j : Tile n N) : cell R j ⊆ box n R := by
  intro x hx
  exact mem_univ_pi.mpr fun i => strip_sub hr (j i) (mem_univ_pi.mp hx i)

theorem cells_cover (hr : 0 < R) (hn : 0 < N) :
    (⋃ j : Tile n N, cell R j) = box n R := by
  refine Subset.antisymm (iUnion_subset (cell_subset hr)) ?_
  intro x hx
  choose j hj using fun i => strip_mem hr hn (mem_univ_pi.mp hx i)
  exact mem_iUnion.mpr ⟨j,mem_univ_pi.mpr hj⟩

theorem cells_disjoint (hr : 0 < R) :
    Pairwise (Function.onFun Disjoint (cell (n:=n) (N:=N) R)) := by
  intro j k h
  exact disjoint_left.mpr fun _ hx hy => h (funext fun i =>
    strip_index hr (mem_univ_pi.mp hx i) (mem_univ_pi.mp hy i))

theorem center_mem (hr : 0 < R) (hn : 0 < N) (j : Tile n N) : center R j ∈ cell R j := by
  refine mem_univ_pi.mpr fun i => ?_
  have p : 0 < R/(N:ℝ) := by positivity
  change edge R N (j i) < edge R N (j i)+R/N ∧ _ ≤ edge R N ((j i).val+1)
  rw [edge_succ]
  refine ⟨lt_add_of_pos_right _ p,?_⟩
  change edge R N (j i)+R/N ≤ _
  rw [step,mul_div_assoc]
  linarith only [p]

theorem center_axis {j : Tile n N} {x : Space n}
    (hx : x ∈ cell R j) (i : Fin n) : |x i - center R j i| ≤ R/N := by
  obtain ⟨l,u⟩ := mem_univ_pi.mp hx i
  rw [edge_succ,step,mul_div_assoc] at u
  unfold center
  rw [abs_le]
  constructor <;> linarith only [l,u]

theorem center_dist (hr : 0 < R) (hn : 0 < N) {j : Tile n N} {x : Space n}
    (hx : x ∈ cell R j) : dist x (center R j) ≤ R/N := by
  refine (dist_pi_le_iff (by positivity : 0 ≤ R/(N:ℝ))).mpr fun i => ?_
  rw [Real.dist_eq]
  exact center_axis hx i

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


theorem box_measurable (n : ℕ) (R : ℝ) : MeasurableSet (box n R) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem cell_measurable (R : ℝ) (j : Tile n N) : MeasurableSet (cell R j) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem box_in_ball (hr : 0 ≤ R) : box n R ⊆ closedBall 0 R := by
  intro x hx
  refine mem_closedBall.mpr ((dist_pi_le_iff hr).mpr fun i => ?_)
  rw [Real.dist_eq,Pi.zero_apply,sub_zero,abs_le]
  have h := mem_univ_pi.mp hx i
  exact ⟨h.1.le,h.2⟩

theorem box_volume (n : ℕ) (hr : 0 ≤ R) :
    volume (box n R) = ENNReal.ofReal ((2 * R)^n) := by
  rw [box,volume_pi_pi,ENNReal.ofReal_pow (by positivity)]
  simp [Real.volume_Ioc,sub_neg_eq_add,two_mul]

theorem box_ball (n : ℕ) (hr : 0 ≤ R) :
    box n R =ᵐ[volume] closedBall 0 R := by
  refine ae_eq_of_subset_of_measure_ge (box_in_ball hr) ?_ (box_measurable _ _).nullMeasurableSet ?_
  · rw [box_volume n hr,Real.volume_pi_closedBall _ hr,Fintype.card_fin]
  rw [Real.volume_pi_closedBall _ hr]
  exact ENNReal.ofReal_ne_top

theorem weight_pos (n : ℕ) (hr : 0 < R) (hn : 0 < N) :
    0 < weight n N R := pow_pos (step_pos hr hn) _

theorem cell_volume (hr : 0 < R) (hn : 0 < N) (j : Tile n N) :
    volume (cell R j) = ENNReal.ofReal (weight n N R) := by
  rw [cell,volume_pi_pi,weight,ENNReal.ofReal_pow (step_pos hr hn).le]
  simp [strip,Real.volume_Ioc,edge_succ]

theorem cell_finite (hr : 0 < R) (hn : 0 < N) (j : Tile n N) :
    volume (cell R j) < ⊤ := by
  rw [cell_volume hr hn]
  exact ENNReal.ofReal_lt_top

theorem cell_real (hr : 0 < R) (hn : 0 < N) (j : Tile n N) :
    volume.real (cell R j) = weight n N R := by
  rw [Measure.real,cell_volume hr hn,ENNReal.toReal_ofReal (weight_pos n hr hn).le]

theorem cell_ball (hr : 0 < R) (hn : 0 < N) (j : Tile n N) :
    cell R j =ᵐ[volume] closedBall (center R j) (R/N) := by
  have h : 0 ≤ R/(N:ℝ) := by positivity
  refine ae_eq_of_subset_of_measure_ge (fun _ hx => mem_closedBall.mpr (center_dist hr hn hx))
    ?_ (cell_measurable R j).nullMeasurableSet ?_
  · rw [cell_volume hr hn,Real.volume_pi_closedBall _ h,Fintype.card_fin,
      weight,step,mul_div_assoc]
  rw [Real.volume_pi_closedBall _ h]
  exact ENNReal.ofReal_ne_top

theorem cells_weight (n : ℕ) (R : ℝ) (hn : 0 < N) :
    (∑ _j : Tile n N, weight n N R) = (2*R)^n := by
  have a : (N:ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,weight,step,← mul_pow,mul_div_cancel₀ _ a]

variable {f : Space n → ℝ}

theorem piecewise (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (box n R)) :
    (∫ x in box n R, f x) = ∑ j : Tile n N, ∫ x in cell R j, f x := by
  conv_lhs => rw [← cells_cover hr hn]
  exact integral_fintype_iUnion (cell_measurable R) (cells_disjoint hr)
    fun j => hf.mono_set (cell_subset hr j)

theorem pieces_ball (hr : 0 < R) (hn : 0 < N)
    (hf : IntegrableOn f (closedBall 0 R)) :
    (∫ x in closedBall 0 R, f x) = ∑ j : Tile n N, ∫ x in cell R j, f x :=
  (setIntegral_congr_set (box_ball n hr.le).symm).trans
    (piecewise hr hn (hf.mono_set (box_in_ball hr.le)))

theorem pieces_univ (hr : 0 < R) (hn : 0 < N) (hf : Integrable f)
    (hz : ∀ x ∉ closedBall 0 R, f x = 0) :
    (∫ x, f x) = ∑ j : Tile n N, ∫ x in cell R j, f x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm.trans
    (pieces_ball hr hn hf.integrableOn)

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


/-- Weighted values on a uniform midpoint grid. The input may come
from a rounded evaluation, a table of observations, or an enclosure. -/
def midpoint (R : ℝ) (y : Tile n N → ℝ) := ∑ j, weight n N R * y j

def samples (N : ℕ) (R : ℝ) (f : Space n → ℝ) (j : Tile n N) := f (center R j)

variable {f : Space n → ℝ} {y : Tile n N → ℝ}

theorem midpoint_const (n : ℕ) (hn : 0 < N) (R c : ℝ) :
    midpoint R (fun _ : Tile n N => c) = (2*R)^n * c := by
  rw [midpoint,← Finset.sum_mul,cells_weight _ _ hn]

theorem cell_error (hr : 0 < R) (hn : 0 < N) (j : Tile n N) (c : ℝ)
    (hf : IntegrableOn f (cell R j)) :
    (∫ x in cell R j, f x) - weight n N R * c = ∫ x in cell R j, (f x - c) := by
  rw [integral_sub hf (integrableOn_const.mpr (.inr (cell_finite hr hn j))),
    setIntegral_const,cell_real hr hn,smul_eq_mul]

/-- Different measurable envelopes, and different exceptional sets,
are allowed on every cell. The function can have jumps. -/
theorem envelope (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (box n R))
    {E : Tile n N → Space n → ℝ} (he : ∀ j, IntegrableOn (E j) (cell R j))
    (h : ∀ j : Tile n N, ∀ᵐ x ∂volume.restrict (cell R j), |f x - y j| ≤ E j x) :
    |(∫ x in box n R, f x) - midpoint R y| ≤
      ∑ j, ∫ x in cell R j, E j x := by
  rw [piecewise hr hn hf,midpoint,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  rw [cell_error hr hn j _ (hf.mono_set (cell_subset hr j)),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (he j)
  simpa only [Real.norm_eq_abs] using h j

theorem weighted (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (box n R))
    {e : Tile n N → ℝ}
    (h : ∀ j : Tile n N, ∀ᵐ x ∂volume.restrict (cell R j), |f x - y j| ≤ e j) :
    |(∫ x in box n R, f x) - midpoint R y| ≤ midpoint R e := by
  have k := envelope hr hn hf (y:=y) (E:=fun j _ => e j)
    (fun j => integrableOn_const.mpr (.inr (cell_finite hr hn j))) h
  simpa only [setIntegral_const,cell_real hr hn,smul_eq_mul,midpoint] using k

theorem constant_bound (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (box n R))
    {e : ℝ}
    (h : ∀ j : Tile n N, ∀ᵐ x ∂volume.restrict (cell R j), |f x - y j| ≤ e) :
    |(∫ x in box n R, f x) - midpoint R y| ≤ (2*R)^n * e := by
  rw [← midpoint_const n hn]
  exact weighted hr hn hf h

theorem axis_weighted (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (box n R))
    {L : Tile n N → Fin n → ℝ} {e : Tile n N → ℝ}
    (hl : ∀ j i, 0 ≤ L j i)
    (h : ∀ j : Tile n N, ∀ᵐ x ∂volume.restrict (cell R j),
      |f x - y j| ≤ (∑ i, L j i * |x i - center R j i|) + e j) :
    |(∫ x in box n R, f x) - midpoint R y| ≤
      midpoint R (fun j => (∑ i, L j i) * (R/N) + e j) := by
  refine weighted hr hn hf fun j => ?_
  filter_upwards [ae_restrict_mem (cell_measurable R j),h j] with x hx he
  rw [Finset.sum_mul]
  exact he.trans (add_le_add_right (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (center_axis hx i) (hl j i)) _)

theorem lipschitz (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (box n R))
    {L ε : ℝ} (hl : 0 ≤ L)
    (h : ∀ j : Tile n N, ∀ᵐ x ∂volume.restrict (cell R j),
      |f x - f (center R j)| ≤ L * dist x (center R j))
    (he : ∀ j, |f (center R j) - y j| ≤ ε) :
    |(∫ x in box n R, f x) - midpoint R y| ≤ (2*R)^n * (L * (R/N) + ε) := by
  refine constant_bound hr hn hf fun j => ?_
  filter_upwards [ae_restrict_mem (cell_measurable R j),h j] with x hx hk
  exact (abs_sub_le _ (f (center R j)) _).trans
    (add_le_add (hk.trans (mul_le_mul_of_nonneg_left (center_dist hr hn hx) hl)) (he j))

theorem lipschitz_ball (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (closedBall 0 R))
    {L ε : ℝ} (hl : 0 ≤ L)
    (h : ∀ x ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R, |f x - f z| ≤ L*dist x z)
    (he : ∀ j, |f (center R j) - y j| ≤ ε) :
    |(∫ x in closedBall 0 R, f x) - midpoint R y| ≤ (2*R)^n * (L * (R/N) + ε) := by
  rw [← setIntegral_congr_set (f:=f) (box_ball n hr.le)]
  refine lipschitz hr hn (hf.mono_set (box_in_ball hr.le)) hl (fun j => ?_) he
  have sub : cell R j ⊆ closedBall 0 R := (cell_subset hr j).trans (box_in_ball hr.le)
  filter_upwards [ae_restrict_mem (cell_measurable R j)] with x hx
  exact h x (sub hx) _ (sub (center_mem hr hn j))

theorem lipschitz_univ (hr : 0 < R) (hn : 0 < N)
    (hz : ∀ x ∉ closedBall 0 R, f x = 0)
    {L ε : ℝ} (hl : 0 ≤ L)
    (h : ∀ x ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R, |f x - f z| ≤ L*dist x z)
    (he : ∀ j, |f (center R j) - y j| ≤ ε) :
    |(∫ x, f x) - midpoint R y| ≤ (2*R)^n * (L * (R/N) + ε) := by
  have c : LipschitzOnWith L.toNNReal f (closedBall 0 R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz'
    rw [Real.dist_eq,Real.coe_toNNReal _ hl]
    exact h x hx z hz'
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact lipschitz_ball hr hn
    (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) hl h he

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


variable {f : Space n → ℝ} {y : Tile n N → ℝ}

/-- A common integrable remainder is charged once after summing the
cell estimates. Its support may cross the grid and have arbitrarily
many connected components. -/
theorem residual_weighted (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (box n R))
    {e : Tile n N → ℝ} {g : Space n → ℝ} (hg : IntegrableOn g (box n R))
    (h : ∀ j, ∀ᵐ x ∂volume.restrict (cell R j), |f x - y j| ≤ e j + g x) :
    |(∫ x in box n R, f x) - midpoint R y| ≤ midpoint R e + ∫ x in box n R, g x := by
  have hi (j : Tile n N) : IntegrableOn (fun _ => e j) (cell R j) :=
    integrableOn_const.mpr (.inr (cell_finite hr hn j))
  have hj (j : Tile n N) := hg.mono_set (cell_subset hr j)
  have v := envelope hr hn hf (E:=fun j x => e j + g x) (fun j => (hi j).add (hj j)) h
  conv_rhs => rw [piecewise hr hn hg,midpoint,← Finset.sum_add_distrib]
  apply v.trans
  apply Finset.sum_le_sum
  intro j _
  rw [integral_add (hi j) (hj j),setIntegral_const,cell_real hr hn,smul_eq_mul]

theorem surcharge (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (box n R))
    {U : Set (Space n)} (hu : MeasurableSet U) {e J : ℝ}
    (h : ∀ j, ∀ᵐ x ∂volume.restrict (cell R j),
        |f x - y j| ≤ e + U.indicator (fun _ => J) x) :
    |(∫ x in box n R, f x) - midpoint R y| ≤
      (2*R)^n * e + volume.real (box n R ∩ U) * J := by
  have f₀ : IntegrableOn (fun _ => J) (box n R) :=
    integrableOn_const.mpr (.inr (by rw [box_volume _ hr.le];exact ENNReal.ofReal_lt_top))
  have b := residual_weighted hr hn hf (e:=fun _ => e) (f₀.indicator hu) h
  rwa [midpoint_const n hn,setIntegral_indicator hu,setIntegral_const,smul_eq_mul] at b

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


/-- Coordinates, weights and stopping counts computed with rational arithmetic. -/
def centerQ (r : ℚ) (j : Tile n N) (i : Fin n) : ℚ :=
  -r + (j i : ℕ) * (2*r/N) + r/N

def weightQ (n N : ℕ) (r : ℚ) := (2*r/N)^n

def midpointQ (r : ℚ) (y : Tile n N → ℚ) := ∑ j, weightQ n N r * y j

def estimateQ (r : ℚ) (N : ℕ) (g : (Fin n → ℚ) → ℚ) :=
  midpointQ r (fun j : Tile n N => g (centerQ r j))

def boundQ (n N : ℕ) (r L ε : ℚ) := (2*r)^n * (L * (r/N) + ε)

def toSpace (x : Fin n → ℚ) : Space n := fun i => x i

theorem center_cast (r : ℚ) (j : Tile n N) :
    toSpace (centerQ r j) = center r j := by
  funext i
  simp [toSpace,centerQ,center,edge,step]

theorem weight_cast (n N : ℕ) (r : ℚ) : (weightQ n N r : ℝ) = weight n N r := by
  simp [weightQ,weight,step]

theorem midpoint_cast (r : ℚ) (y : Tile n N → ℚ) :
    (midpointQ r y : ℝ) = midpoint r (fun j => (y j : ℝ)) := by
  simp [midpointQ,midpoint,weight_cast]

theorem bound_cast (n N : ℕ) (r L ε : ℚ) : (boundQ n N r L ε : ℝ) =
    (2*(r:ℝ))^n * (L * ((r:ℝ)/N) + ε) := by
  simp [boundQ]

variable {f : Space n → ℝ} {r L ε : ℚ} {g : (Fin n → ℚ) → ℚ}

theorem rational_ball (hr : 0 < r) (hn : 0 < N) (hl : 0 ≤ L)
    (hf : IntegrableOn f (closedBall 0 r))
    (h : ∀ j : Tile n N, ∀ᵐ x ∂volume.restrict (cell r j),
      |f x - f (center r j)| ≤ (L:ℝ) * dist x (center r j))
    (he : ∀ j : Tile n N,
      |f (toSpace (centerQ r j)) - (g (centerQ r j):ℝ)| ≤ (ε:ℝ)) :
    |(∫ x in closedBall 0 r, f x) - (estimateQ r N g:ℝ)| ≤ (boundQ n N r L ε:ℝ) := by
  have hp : 0 < (r:ℝ) := Rat.cast_pos.mpr hr
  rw [estimateQ,midpoint_cast,bound_cast,← setIntegral_congr_set (f:=f) (box_ball n hp.le)]
  refine lipschitz hp hn (hf.mono_set (box_in_ball hp.le)) (Rat.cast_nonneg.mpr hl) h ?_
  simpa only [center_cast] using he

theorem rational_univ (hr : 0 < r) (hn : 0 < N) (hl : 0 ≤ L)
    (hz : ∀ x ∉ closedBall 0 r, f x = 0)
    (h : ∀ x ∈ closedBall 0 r, ∀ z ∈ closedBall 0 r, |f x - f z| ≤ (L:ℝ)*dist x z)
    (he : ∀ j : Tile n N,
      |f (toSpace (centerQ r j)) - (g (centerQ r j):ℝ)| ≤ (ε:ℝ)) :
    |(∫ x, f x) - (estimateQ r N g:ℝ)| ≤ (boundQ n N r L ε:ℝ) := by
  rw [estimateQ,midpoint_cast,bound_cast]
  refine lipschitz_univ (Rat.cast_pos.mpr hr) hn hz (Rat.cast_nonneg.mpr hl) h ?_
  simpa only [center_cast] using he

def countQ (n : ℕ) (r L ε τ : ℚ) :=
  ⌊(2*r)^n * L * r / (τ - (2*r)^n * ε)⌋₊ + 1

theorem count_pos (n : ℕ) (r L ε τ : ℚ) : 0 < countQ n r L ε τ := Nat.succ_pos _

theorem count_iff (n : ℕ) {τ : ℚ} (hr : 0 < r) (hn : 0 < N) (hl : 0 ≤ L)
    (ht : (2*r)^n * ε < τ) :
    boundQ n N r L ε < τ ↔ countQ n r L ε τ ≤ N := by
  have h : 0 < (N:ℚ) := by positivity
  have p := sub_pos.mpr ht
  rw [countQ,Nat.add_one_le_iff,Nat.floor_lt (by positivity),div_lt_iff₀ p,
    boundQ,mul_add,← mul_div_assoc,← mul_div_assoc,← lt_sub_iff_add_lt,div_lt_iff₀ h,mul_comm _ (N:ℚ),← mul_assoc ((2*r)^n) L r]

theorem count_spec (n : ℕ) {τ : ℚ} (hr : 0 < r) (hl : 0 ≤ L)
    (ht : (2*r)^n * ε < τ) : boundQ n (countQ n r L ε τ) r L ε < τ :=
  (count_iff n hr (count_pos _ _ _ _ _) hl ht).mpr le_rfl

end Kasumi.Quadrature

end

#print axioms Kasumi.Quadrature.step_pos
#print axioms Kasumi.Quadrature.edge_zero
#print axioms Kasumi.Quadrature.edge_last
#print axioms Kasumi.Quadrature.edge_succ
#print axioms Kasumi.Quadrature.edge_mono
#print axioms Kasumi.Quadrature.strip_mem
#print axioms Kasumi.Quadrature.strip_index
#print axioms Kasumi.Quadrature.strip_sub
#print axioms Kasumi.Quadrature.cell_subset
#print axioms Kasumi.Quadrature.cells_cover
#print axioms Kasumi.Quadrature.cells_disjoint
#print axioms Kasumi.Quadrature.center_mem
#print axioms Kasumi.Quadrature.center_axis
#print axioms Kasumi.Quadrature.center_dist
#print axioms Kasumi.Quadrature.box_measurable
#print axioms Kasumi.Quadrature.cell_measurable
#print axioms Kasumi.Quadrature.box_in_ball
#print axioms Kasumi.Quadrature.box_volume
#print axioms Kasumi.Quadrature.box_ball
#print axioms Kasumi.Quadrature.weight_pos
#print axioms Kasumi.Quadrature.cell_volume
#print axioms Kasumi.Quadrature.cell_finite
#print axioms Kasumi.Quadrature.cell_real
#print axioms Kasumi.Quadrature.cell_ball
#print axioms Kasumi.Quadrature.cells_weight
#print axioms Kasumi.Quadrature.piecewise
#print axioms Kasumi.Quadrature.pieces_ball
#print axioms Kasumi.Quadrature.pieces_univ
#print axioms Kasumi.Quadrature.midpoint_const
#print axioms Kasumi.Quadrature.cell_error
#print axioms Kasumi.Quadrature.envelope
#print axioms Kasumi.Quadrature.weighted
#print axioms Kasumi.Quadrature.constant_bound
#print axioms Kasumi.Quadrature.axis_weighted
#print axioms Kasumi.Quadrature.lipschitz
#print axioms Kasumi.Quadrature.lipschitz_ball
#print axioms Kasumi.Quadrature.lipschitz_univ
#print axioms Kasumi.Quadrature.residual_weighted
#print axioms Kasumi.Quadrature.surcharge
#print axioms Kasumi.Quadrature.center_cast
#print axioms Kasumi.Quadrature.weight_cast
#print axioms Kasumi.Quadrature.midpoint_cast
#print axioms Kasumi.Quadrature.bound_cast
#print axioms Kasumi.Quadrature.rational_ball
#print axioms Kasumi.Quadrature.rational_univ
#print axioms Kasumi.Quadrature.count_pos
#print axioms Kasumi.Quadrature.count_iff
#print axioms Kasumi.Quadrature.count_spec
