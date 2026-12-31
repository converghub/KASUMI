import quad_cube
import quad_cube_optimal

/-! Cubature across a graph in an arbitrary coordinate direction.
Exact cut volumes, two one-sided sampled traces, measurable moving heights,
and independent cell and column error budgets. Heights are not rounded
to a grid face by the cut rule. The ordinary centre decision is compared
with the same data, including the actual rounding distance. -/
noncomputable section

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Graph

/-- The coordinate dropped by proj is the normal coordinate of a column.
There is no regularity restriction on the projection of a graph onto it. -/
def proj (i : Fin (n+1)) (x : Space (n+1)) : Space n := fun k => x (i.succAbove k)
def col (i : Fin (n+1)) (j : Tile (n+1) N) : Tile n N := fun k => j (i.succAbove k)

theorem proj_meas (i : Fin (n+1)) : Measurable (proj i) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem proj_cell (i : Fin (n+1)) {j : Tile (n+1) N} {x : Space (n+1)}
    (hx : x ∈ cell R j) : proj i x ∈ cell R (col i j) :=
  mem_univ_pi.mpr fun _ => mem_univ_pi.mp hx _

theorem proj_center (i : Fin (n+1)) (R : ℝ) (j : Tile (n+1) N) :
    proj i (center R j) = center R (col i j) := rfl

theorem proj_box (i : Fin (n+1)) {x : Space (n+1)}
    (hx : x ∈ box (n+1) R) : proj i x ∈ box n R :=
  mem_univ_pi.mpr fun _ => mem_univ_pi.mp hx _

def address (R : ℝ) (N : ℕ) (t : ℝ) := ⌊(t + R + R/N) / step R N⌋
def snap (R : ℝ) (N : ℕ) (t : ℝ) := -R + (address R N t:ℝ) * step R N

theorem snap_bound (hr : 0 < R) (hn : 0 < N) (t : ℝ) : |snap R N t - t| ≤ R/N := by
  have hs := step_pos hr hn
  have a := (le_div_iff₀ hs).mp (Int.floor_le ((t+R+R/N)/step R N))
  have b := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one ((t+R+R/N)/step R N))
  have w : step R N = 2 * (R/N) := mul_div_assoc _ _ _
  rw [snap,address,abs_le]
  constructor <;> linarith only [a,b,w]

theorem address_iff (hr : 0 < R) (hn : 0 < N) (t : ℝ) (j : Fin N) :
    (j.val:ℤ) + 1 ≤ address R N t ↔ edge R N j + R/N ≤ t := by
  have hs := step_pos hr hn
  have w : step R N = 2 * (R/N) := mul_div_assoc _ _ _
  rw [address,Int.le_floor,le_div_iff₀ hs,Int.cast_add,Int.cast_one,Int.cast_natCast,edge]
  constructor <;> intro h <;> linarith only [h,w]

/-- Equality at a tag goes to the lower cell. This convention corresponds
to the upper edge of that cell, even when the height is outside the box. -/
theorem snap_iff (hr : 0 < R) (hn : 0 < N) (t : ℝ)
    {x : ℝ} {j : Fin N} (hx : x ∈ strip R j) :
    x ≤ snap R N t ↔ edge R N j + R/N ≤ t := by
  rw [← address_iff hr hn]
  constructor
  · intro e
    have h : (j.val:ℝ) * step R N < (address R N t:ℝ) * step R N :=
      lt_of_add_lt_add_left (hx.1.trans_le e)
    have lt := lt_of_mul_lt_mul_right h (step_pos hr hn).le
    have k : (j.val:ℤ) < address R N t := by
      apply (Int.cast_lt (R:=ℝ)).mp
      simpa only [Int.cast_natCast] using lt
    exact Int.add_one_le_of_lt k
  intro h
  have c := Int.cast_le (R:=ℝ) |>.mpr h
  rw [Int.cast_add,Int.cast_natCast,Int.cast_one] at c
  apply hx.2.trans
  rw [edge,snap,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (mul_le_mul_of_nonneg_right c (step_pos hr hn).le) _

/-- In a transverse column the grid sees exactly one threshold, constant
throughout the entire column. All values outside the grid base are zero. -/
def column (R : ℝ) (t : Tile n N → ℝ) (z : Space n) :=
  ∑ j, (cell R j).indicator (fun _ => t j) z

theorem column_meas (R : ℝ) (t : Tile n N → ℝ) : Measurable (column R t) :=
  Finset.measurable_sum _ fun j _ => measurable_const.indicator (cell_measurable R j)

theorem column_eq (hr : 0 < R) (t : Tile n N → ℝ) {z : Space n} {j : Tile n N}
    (hz : z ∈ cell R j) : column R t z = t j := by
  rw [column,Finset.sum_eq_single j]
  · exact indicator_of_mem hz _
  · intro k _ h
    exact indicator_of_not_mem (show z ∉ cell R k from fun e =>
      disjoint_left.mp (cells_disjoint hr h) e hz) _
  simp

def staircase (R : ℝ) (t : Tile n N → ℝ) := column R (fun j => snap R N (t j))

theorem stair_meas (R : ℝ) (t : Tile n N → ℝ) : Measurable (staircase R t) :=
  column_meas _ _

theorem stair_eq (hr : 0 < R) (t : Tile n N → ℝ) {z : Space n} {j : Tile n N}
    (hz : z ∈ cell R j) : staircase R t z = snap R N (t j) :=
  column_eq hr _ hz

theorem stair_iff (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (t : Tile n N → ℝ)
    {j : Tile (n+1) N} {x : Space (n+1)} (hx : x ∈ cell R j) :
    x i ≤ staircase R t (proj i x) ↔ center R j i ≤ t (col i j) := by
  rw [stair_eq hr t (proj_cell i hx)]
  exact snap_iff hr hn _ (mem_univ_pi.mp hx i)

end Graph

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Graph
open scoped symmDiff

def ins (i : Fin (n+1)) (u : ℝ) (z : Space n) : Space (n+1) :=
  Fin.insertNth (α:=fun _ => ℝ) i u z

theorem ins_same (i : Fin (n+1)) (u : ℝ) (z : Space n) : ins i u z i = u :=
  Fin.insertNth_apply_same (α:=fun _ => ℝ) i u z

theorem proj_ins (i : Fin (n+1)) (u : ℝ) (z : Space n) : proj i (ins i u z) = z :=
  Fin.removeNth_insertNth (α:=fun _ => ℝ) i u z

def lower (i : Fin (n+1)) (g : Space n → ℝ) := {x | x i ≤ g (proj i x)}
def changed (i : Fin (n+1)) (g h : Space n → ℝ) := lower i g ∆ lower i h

variable {g h : Space n → ℝ}

theorem lower_meas (i : Fin (n+1)) (hg : Measurable g) : MeasurableSet (lower i g) :=
  measurableSet_le (measurable_pi_apply _) (hg.comp (proj_meas i))

theorem changed_meas (i : Fin (n+1)) (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet (changed i g h) :=
  (lower_meas i hg).symmDiff (lower_meas i hh)

theorem fibre (i : Fin (n+1)) (g h : Space n → ℝ) (u : ℝ) (z : Space n) :
    ins i u z ∈ changed i g h ↔ u ∈ Ioc (min (g z) (h z)) (max (g z) (h z)) := by
  simp only [changed, mem_symmDiff, lower, mem_setOf_eq, ins_same, proj_ins,
    not_le, mem_Ioc, min_lt_iff, le_max_iff]
  constructor
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact ⟨Or.inr b, Or.inl a⟩
    · exact ⟨Or.inl b, Or.inr a⟩
  rintro ⟨(a|a), (b|b)⟩
  · exact (not_lt.mpr b a).elim
  · exact Or.inr ⟨b,a⟩
  · exact Or.inl ⟨b,a⟩
  · exact (not_lt.mpr b a).elim

/-- On each fibre the decisions differ on one interval, with length the
absolute height difference. This also applies to discontinuous heights. -/
theorem fibre_volume (i : Fin (n+1)) (hg : Measurable g) (hh : Measurable h)
    {S : Set (Space n)} (hs : MeasurableSet S) :
    volume (changed i g h ∩ proj i ⁻¹' S) =
      ∫⁻ z in S, ENNReal.ofReal |g z - h z| := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have ep : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  have hc := (changed_meas i hg hh).inter (hs.preimage (proj_meas i))
  rw [← ep.measure_preimage_emb e.measurableEmbedding (changed i g h ∩ proj i ⁻¹' S)]
  change volume.prod volume (e ⁻¹' (changed i g h ∩ proj i ⁻¹' S)) = _
  rw [Measure.prod_apply_symm (e.measurable hc), ← lintegral_indicator hs]
  apply lintegral_congr
  intro z
  change volume {u | ins i u z ∈ changed i g h ∩ proj i ⁻¹' S} = _
  by_cases hz : z ∈ S
  · have ht : {u | ins i u z ∈ changed i g h ∩ proj i ⁻¹' S} =
        Ioc (min (g z) (h z)) (max (g z) (h z)) := by
      ext u
      simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, proj_ins, hz,
        and_true, fibre]
    rw [ht, Real.volume_Ioc, max_sub_min_eq_abs, abs_sub_comm, indicator_of_mem hz]
  have ht : {u | ins i u z ∈ changed i g h ∩ proj i ⁻¹' S} = ∅ := by
    ext u
    simp [proj_ins, hz]
  rw [ht, measure_empty, indicator_of_not_mem hz]

theorem volume_bound (hr : 0 < R) (i : Fin (n+1)) (hg : Measurable g) (hh : Measurable h)
    {d : ℝ} (hd : 0 ≤ d) (he : ∀ z ∈ box n R, |g z - h z| ≤ d) :
    volume.real (box (n+1) R ∩ changed i g h) ≤ (2*R)^n * d := by
  have hs : box (n+1) R ∩ changed i g h ⊆ changed i g h ∩ proj i ⁻¹' box n R :=
    fun _ hx => ⟨hx.2, proj_box i hx.1⟩
  have hl : volume (box (n+1) R ∩ changed i g h) ≤ ENNReal.ofReal ((2*R)^n * d) := by
    apply (measure_mono hs).trans
    rw [fibre_volume i hg hh (box_measurable _ _)]
    apply le_trans (b := ∫⁻ _z in box n R, ENNReal.ofReal d)
    · exact setLIntegral_mono' (box_measurable _ _) fun z hz => ENNReal.ofReal_le_ofReal (he z hz)
    rw [setLIntegral_const,box_volume n hr.le,ENNReal.ofReal_mul (by positivity),mul_comm]
  simpa only [Measure.real,ENNReal.toReal_ofReal (show 0 ≤ (2*R)^n * d by positivity)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top hl

theorem stair_bound (hr : 0 < R) (hn : 0 < N) (t : Tile n N → ℝ)
    {δ : ℝ} (he : ∀ j, ∀ z ∈ cell R j, |g z - t j| ≤ δ) :
    ∀ z ∈ box n R, |g z - staircase R t z| ≤ δ + R/N := by
  intro z hz
  rw [← cells_cover hr hn] at hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  rw [stair_eq hr t hj]
  exact (abs_sub_le _ (t j) _).trans (add_le_add (he j z hj)
    (by rw [abs_sub_comm]; exact snap_bound hr hn _))

end Graph

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Graph

def lo (R : ℝ) (j : Fin N) := edge R N j
def hi (R : ℝ) (j : Fin N) := edge R N (j.val+1)
def depth (R : ℝ) (j : Fin N) (t : ℝ) := max 0 (min (hi R j) t - lo R j)

def sliced (i : Fin (n+1)) (R : ℝ) (j : Tile (n+1) N) (t : ℝ) (k : Fin (n+1)) :=
  if k = i then Ioc (lo R (j i)) (min (hi R (j i)) t) else strip R (j k)

theorem slice_set (i : Fin (n+1)) (R : ℝ) (j : Tile (n+1) N) (t : ℝ) :
    cell R j ∩ {x | x i ≤ t} = univ.pi (sliced i R j t) := by
  ext x
  rw [mem_inter_iff,mem_setOf_eq,mem_univ_pi]
  constructor
  · rintro ⟨hx,ht⟩ k
    have hk := mem_univ_pi.mp hx k
    by_cases e : k = i
    · subst k
      rw [sliced,if_pos rfl]
      exact ⟨hk.1,le_min hk.2 ht⟩
    rwa [sliced,if_neg e]
  intro hx
  have e := hx i
  rw [sliced,if_pos rfl] at e
  refine ⟨mem_univ_pi.mpr fun k => ?_,(le_min_iff.mp e.2).2⟩
  by_cases h : k = i
  · subst k
    exact ⟨e.1,(le_min_iff.mp e.2).1⟩
  simpa only [sliced,if_neg h] using hx k

theorem slice_volume (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1))
    (j : Tile (n+1) N) (t : ℝ) :
    volume.real (cell R j ∩ {x | x i ≤ t}) = weight n N R * depth R (j i) t := by
  rw [Measure.real,slice_set,volume_pi_pi,Fin.prod_univ_succAbove _ i]
  have e : (∏ k, volume (sliced i R j t (i.succAbove k))) =
      ENNReal.ofReal (weight n N R) := by
    rw [← cell_volume hr hn (col i j),cell,volume_pi_pi]
    apply Finset.prod_congr rfl
    intro k _
    rw [sliced,if_neg (Fin.succAbove_ne _ _)]
    rfl
  rw [e,sliced,if_pos rfl,Real.volume_Ioc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (weight_pos _ hr hn).le,ENNReal.toReal_ofReal',depth,mul_comm]
  simp [max_comm]

theorem column_slice (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1))
    (j : Tile (n+1) N) (t : Tile n N → ℝ) :
    volume.real (cell R j ∩ lower i (column R t)) =
      weight n N R * depth R (j i) (t (col i j)) := by
  have e : cell R j ∩ lower i (column R t) = cell R j ∩ {x | x i ≤ t (col i j)} := by
    ext x
    by_cases hx : x ∈ cell R j
    · simp only [mem_inter_iff,hx,lower,mem_setOf_eq,column_eq hr t (proj_cell i hx)]
    simp [hx]
  rw [e,slice_volume hr hn]

/-- The actual lower- and upper-side fields. -/
def piece (i : Fin (n+1)) (g : Space n → ℝ) (a b : Space (n+1) → ℝ) (x : Space (n+1)) :=
  if x i ≤ g (proj i x) then a x else b x

/-- Exact integration of two constants separated by a reconstructed
column height. Heights outside the box are allowed. -/
def cutRule (i : Fin (n+1)) (R : ℝ) (t : Tile n N → ℝ)
    (a b : Tile (n+1) N → ℝ) :=
  ∑ j, (weight (n+1) N R * b j +
    weight n N R * depth R (j i) (t (col i j)) * (a j - b j))

theorem piece_eq (i : Fin (n+1)) (g : Space n → ℝ) (a b : Space (n+1) → ℝ) :
    piece i g a b = fun x => b x + (lower i g).indicator (fun z => a z - b z) x := by
  funext x
  by_cases hx : x i ≤ g (proj i x)
  · rw [piece,if_pos hx,indicator_of_mem (show x ∈ lower i g from hx)]
    ring
  rw [piece,if_neg hx,indicator_of_not_mem (show x ∉ lower i g from hx),add_zero]

theorem piece_int (i : Fin (n+1)) {g : Space n → ℝ} (hg : Measurable g)
    {a b : Space (n+1) → ℝ} {S : Set (Space (n+1))} (ha : IntegrableOn a S)
    (hb : IntegrableOn b S) : IntegrableOn (piece i g a b) S := by
  rw [piece_eq]
  exact hb.add ((ha.sub hb).indicator (lower_meas _ hg))

theorem trace_int (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1))
    (t : Tile n N → ℝ) (j : Tile (n+1) N) (a b : ℝ) :
    IntegrableOn (piece i (column R t) (fun _ => a) (fun _ => b)) (cell R j) :=
  piece_int i (column_meas _ _) (integrableOn_const.mpr (.inr (cell_finite hr hn j)))
    (integrableOn_const.mpr (.inr (cell_finite hr hn j)))

theorem cut_value (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1))
    (t : Tile n N → ℝ) (a b : Tile (n+1) N → ℝ) :
    (∑ j, ∫ x in cell R j, piece i (column R t) (fun _ => a j) (fun _ => b j) x) =
      cutRule i R t a b := by
  apply Finset.sum_congr rfl
  intro j _
  have h (c : ℝ) : IntegrableOn (fun _ => c) (cell R j) :=
    integrableOn_const.mpr (.inr (cell_finite hr hn j))
  have hm := lower_meas i (column_meas R t)
  rw [piece_eq,integral_add (h _) ((h (a j - b j)).indicator hm),
    setIntegral_indicator hm,setIntegral_const,setIntegral_const,column_slice hr hn,
    cell_real hr hn,smul_eq_mul,smul_eq_mul]

end Graph

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Graph
variable {g : Space n → ℝ} {t H η : Tile n N → ℝ}

theorem height_cell (hr : 0 < R) (hn : 0 < N) (hg : Measurable g)
    (j : Tile n N) {h e : ℝ}
    (he : ∀ᵐ z ∂volume.restrict (cell R j),
      |g z - t j| ≤ h * dist z (center R j) + e) :
    IntegrableOn (fun z => |g z - column R t z|) (cell R j) ∧
    (∫ z in cell R j, |g z - column R t z|) ≤ weight n N R * (h * meanDist n (R/N) + e) := by
  let d := fun z => |g z - column R t z|
  have hm : Measurable d := continuous_abs.measurable.comp (hg.sub (column_meas _ _))
  have ht : ∀ᵐ z ∂volume.restrict (cell R j), d z ≤ h * dist z (center R j) + e := by
    filter_upwards [ae_restrict_mem (cell_measurable R j),he] with z hz hd
    dsimp only [d]
    rwa [column_eq hr t hz]
  have hint : IntegrableOn d (cell R j) := by
    apply Integrable.mono' (affine_int hr hn j h e) hm.aestronglyMeasurable
    filter_upwards [ht] with z hz
    rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ d z from abs_nonneg _)]
  refine ⟨hint,?_⟩
  rw [← affine_value hr hn]
  exact integral_mono_ae hint (affine_int hr hn _ _ _) ht

/-- Height error integrated over the transverse grid. The constants can be
different in every column. The estimated heights need not be continuous. -/
theorem height_error (hr : 0 < R) (hn : 0 < N) (hg : Measurable g)
    (he : ∀ j, ∀ᵐ z ∂volume.restrict (cell R j),
      |g z - t j| ≤ H j * dist z (center R j) + η j) :
    IntegrableOn (fun z => |g z - column R t z|) (box n R) ∧
    (∫ z in box n R, |g z - column R t z|) ≤
      midpoint R (fun j => H j * meanDist n (R/N) + η j) := by
  have h (j : Tile n N) := height_cell (t:=t) hr hn hg j (he j)
  have hint : IntegrableOn (fun z => |g z - column R t z|) (box n R) := by
    rw [← cells_cover hr hn,integrableOn_finite_iUnion]
    exact fun j => (h j).1
  refine ⟨hint,?_⟩
  rw [piecewise hr hn hint,midpoint]
  exact Finset.sum_le_sum fun j _ => (h j).2

theorem changed_bound (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (hg : Measurable g)
    (he : ∀ j, ∀ᵐ z ∂volume.restrict (cell R j),
      |g z - t j| ≤ H j * dist z (center R j) + η j) :
    volume.real (box (n+1) R ∩ changed i g (column R t)) ≤
      midpoint R (fun j => H j * meanDist n (R/N) + η j) := by
  obtain ⟨hint,hle⟩ := height_error hr hn hg he
  have hs : box (n+1) R ∩ changed i g (column R t) ⊆
      changed i g (column R t) ∩ proj i ⁻¹' box n R :=
    fun _ hx => ⟨hx.2,proj_box i hx.1⟩
  have e := fibre_volume i hg (column_meas R t) (box_measurable n R)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)] at e
  apply le_trans _ hle
  rw [Measure.real]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hs).trans_eq e)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] at h

/-- A disagreement costs at most the gap between the two computed traces.
No separate bound on the unknown physical jump is required. -/
theorem decision_error (i : Fin (n+1)) (g h : Space n → ℝ)
    (a b : Space (n+1) → ℝ) (x : Space (n+1)) (u v e J : ℝ)
    (ha : |a x - u| ≤ e) (hb : |b x - v| ≤ e) (hj : |u-v| ≤ J) :
    |piece i g a b x - piece i h (fun _ => u) (fun _ => v) x| ≤
      e + (changed i g h).indicator (fun _ => J) x := by
  have hu : x ∈ changed i g h ↔
      (x i ≤ g (proj i x) ∧ ¬ x i ≤ h (proj i x)) ∨
      (x i ≤ h (proj i x) ∧ ¬ x i ≤ g (proj i x)) := by
    simp only [changed,mem_symmDiff,lower,mem_setOf_eq]
  by_cases gx : x i ≤ g (proj i x) <;> by_cases hx : x i ≤ h (proj i x)
  · have hu' : x ∉ changed i g h := by simp [hu,gx,hx]
    rw [piece,piece,if_pos gx,if_pos hx,indicator_of_not_mem hu',add_zero]
    exact ha
  · rw [piece,piece,if_pos gx,if_neg hx,indicator_of_mem (hu.mpr (Or.inl ⟨gx,hx⟩))]
    exact (abs_sub_le _ u _).trans (add_le_add ha hj)
  · rw [piece,piece,if_neg gx,if_pos hx,indicator_of_mem (hu.mpr (Or.inr ⟨hx,gx⟩))]
    exact (abs_sub_le _ v _).trans (add_le_add hb (by rw [abs_sub_comm];exact hj))
  have hu' : x ∉ changed i g h := by simp [hu,gx,hx]
  rw [piece,piece,if_neg gx,if_neg hx,indicator_of_not_mem hu',add_zero]
  exact hb

end Graph

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Graph
variable {g : Space n → ℝ} {t H η J : Tile n N → ℝ}

def region (i : Fin (n+1)) (R : ℝ) (g : Space n → ℝ) (t : Tile n N → ℝ) (k : Tile n N) :=
  changed i g (column R t) ∩ proj i ⁻¹' cell R k

def charge (i : Fin (n+1)) (R : ℝ) (g : Space n → ℝ) (t J : Tile n N → ℝ) (x : Space (n+1)) :=
  ∑ k, (region i R g t k).indicator (fun _ => J k) x

theorem region_meas (i : Fin (n+1)) (R : ℝ) (hg : Measurable g) (t : Tile n N → ℝ)
    (k : Tile n N) : MeasurableSet (region i R g t k) :=
  (changed_meas i hg (column_meas R t)).inter ((cell_measurable R k).preimage (proj_meas i))

theorem charge_cell (hr : 0 < R) (i : Fin (n+1)) (g : Space n → ℝ) (t J : Tile n N → ℝ)
    {j : Tile (n+1) N} {x : Space (n+1)} (hx : x ∈ cell R j) :
    charge i R g t J x =
      (changed i g (column R t)).indicator (fun _ => J (col i j)) x := by
  rw [charge,Finset.sum_eq_single (col i j)]
  · by_cases h : x ∈ changed i g (column R t)
    · rw [indicator_of_mem (show x ∈ region i R g t (col i j) from ⟨h,proj_cell i hx⟩),
        indicator_of_mem h]
    rw [indicator_of_not_mem (show x ∉ region i R g t (col i j) from fun e => h e.1),
      indicator_of_not_mem h]
  · intro k _ h
    exact indicator_of_not_mem (show x ∉ region i R g t k from fun e =>
      disjoint_left.mp (cells_disjoint hr h) e.2 (proj_cell i hx)) _
  simp

theorem region_bound (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (hg : Measurable g)
    (k : Tile n N) {h e : ℝ}
    (he : ∀ᵐ z ∂volume.restrict (cell R k), |g z - t k| ≤ h * dist z (center R k) + e) :
    volume.real (box (n+1) R ∩ region i R g t k) ≤
      weight n N R * (h * meanDist n (R/N) + e) := by
  obtain ⟨hint,hle⟩ := height_cell (t:=t) hr hn hg k he
  have a := fibre_volume i hg (column_meas R t) (cell_measurable R k)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)] at a
  apply le_trans _ hle
  rw [Measure.real]
  have hs : box (n+1) R ∩ region i R g t k ⊆ region i R g t k := inter_subset_right
  have b := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hs).trans_eq a)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] at b

/-- The jump penalty in each column uses only its own height uncertainty
and the local gap of the two supplied traces. -/
theorem charge_bound (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (hg : Measurable g)
    (hj : ∀ k, 0 ≤ J k)
    (he : ∀ k, ∀ᵐ z ∂volume.restrict (cell R k),
      |g z - t k| ≤ H k * dist z (center R k) + η k) :
    IntegrableOn (charge i R g t J) (box (n+1) R) ∧
    (∫ x in box (n+1) R, charge i R g t J x) ≤
      midpoint R (fun k => (H k * meanDist n (R/N) + η k) * J k) := by
  have hf (k : Tile n N) : IntegrableOn (fun _ => J k) (box (n+1) R) :=
    integrableOn_const.mpr (.inr (by rw [box_volume _ hr.le];exact ENNReal.ofReal_lt_top))
  have hm (k : Tile n N) := region_meas i R hg t k
  have hi (k : Tile n N) (_ : k ∈ Finset.univ) := (hf k).indicator (hm k)
  refine ⟨integrable_finset_sum Finset.univ hi,?_⟩
  unfold charge
  rw [integral_finset_sum _ hi,midpoint]
  apply Finset.sum_le_sum
  intro k _
  rw [setIntegral_indicator (hm k),setIntegral_const,smul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (region_bound hr hn i hg k (he k)) (hj k)

end Graph

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Graph
variable {g : Space n → ℝ} {t H η J : Tile n N → ℝ}
variable {a b : Space (n+1) → ℝ} {u v L e : Tile (n+1) N → ℝ}

/-- A cut-cell rule integrating the two sampled trace constants in
their exact proportions below and above the reconstructed height.
The two error terms are bulk trace error and graph displacement. -/
theorem cut_weighted (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (hg : Measurable g)
    (hf : IntegrableOn (piece i g a b) (box (n+1) R))
    (hj : ∀ k, 0 ≤ J k) (hgap : ∀ j, |u j - v j| ≤ J (col i j))
    (ht : ∀ k, ∀ᵐ z ∂volume.restrict (cell R k),
      |g z - t k| ≤ H k * dist z (center R k) + η k)
    (ha : ∀ j, ∀ᵐ x ∂volume.restrict (cell R j),
      |a x - u j| ≤ L j * dist x (center R j) + e j)
    (hb : ∀ j, ∀ᵐ x ∂volume.restrict (cell R j),
      |b x - v j| ≤ L j * dist x (center R j) + e j) :
    |(∫ x in box (n+1) R, piece i g a b x) - cutRule i R t u v| ≤
      midpoint R (fun j => L j * meanDist (n+1) (R/N) + e j) +
      midpoint R (fun k => (H k * meanDist n (R/N) + η k) * J k) := by
  obtain ⟨hi,hle⟩ := charge_bound hr hn i hg hj ht
  rw [← cut_value hr hn i t u v]
  refine le_trans (integrated_envelope hr hn hf
    (a:=fun j => piece i (column R t) (fun _ => u j) (fun _ => v j))
    (L:=L) (e:=e) (fun j => trace_int hr hn i t j _ _) hi ?_) (add_le_add_left hle _)
  intro j
  filter_upwards [ae_restrict_mem (cell_measurable R j),ha j,hb j] with x hx h₁ h₂
  rw [charge_cell hr i _ _ _ hx]
  exact decision_error i _ _ _ _ _ _ _ _ _ h₁ h₂ (hgap j)

def choose (i : Fin (n+1)) (R : ℝ) (t : Tile n N → ℝ) (u v : Tile (n+1) N → ℝ)
    (j : Tile (n+1) N) :=
  if center R j i ≤ t (col i j) then u j else v j

/-- The ordinary centre decision is precisely the cut-cell rule with
the reconstructed height rounded to the nearest face. -/
theorem snapped_value (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (t : Tile n N → ℝ)
    (u v : Tile (n+1) N → ℝ) :
    cutRule i R (fun k => snap R N (t k)) u v = midpoint R (choose i R t u v) := by
  rw [← cut_value hr hn,midpoint]
  apply Finset.sum_congr rfl
  intro j _
  have e (x : Space (n+1)) (hx : x ∈ cell R j) :
      piece i (staircase R t) (fun _ => u j) (fun _ => v j) x = choose i R t u v j := by
    simp only [piece,choose,stair_iff hr hn i t hx]
  have h : EqOn (piece i (staircase R t) (fun _ => u j) (fun _ => v j))
      (fun _ => choose i R t u v j) (cell R j) := fun _ hx => e _ hx
  change (∫ x in cell R j, piece i (staircase R t) (fun _ => u j) (fun _ => v j) x) = _
  rw [setIntegral_congr_fun (cell_measurable R j) h,setIntegral_const,smul_eq_mul,cell_real hr hn]

/-- An explicit comparison with the ordinary centre decision. The
additional amount is the actual rounding distance times the local gap,
which is at most the cell radius times that gap. -/
theorem ordinary_weighted (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (hg : Measurable g)
    (hf : IntegrableOn (piece i g a b) (box (n+1) R))
    (hj : ∀ k, 0 ≤ J k) (hgap : ∀ j, |u j - v j| ≤ J (col i j))
    (ht : ∀ k, ∀ᵐ z ∂volume.restrict (cell R k),
      |g z - t k| ≤ H k * dist z (center R k) + η k)
    (ha : ∀ j, ∀ᵐ x ∂volume.restrict (cell R j),
      |a x - u j| ≤ L j * dist x (center R j) + e j)
    (hb : ∀ j, ∀ᵐ x ∂volume.restrict (cell R j),
      |b x - v j| ≤ L j * dist x (center R j) + e j) :
    |(∫ x in box (n+1) R, piece i g a b x) - midpoint R (choose i R t u v)| ≤
      midpoint R (fun j => L j * meanDist (n+1) (R/N) + e j) +
      midpoint R (fun k => (H k * meanDist n (R/N) +
        (η k + |snap R N (t k) - t k|)) * J k) := by
  rw [← snapped_value hr hn]
  refine cut_weighted hr hn i hg hf hj hgap (H:=H)
    (η:=fun k => η k + |snap R N (t k) - t k|) (fun k => ?_) ha hb
  filter_upwards [ht k] with z hz
  rw [← add_assoc,abs_sub_comm (snap R N (t k))]
  exact (abs_sub_le _ (t k) _).trans (add_le_add_right hz _)

end Graph

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Graph
variable {g : Space n → ℝ} {t : Tile n N → ℝ}
variable {a b : Space (n+1) → ℝ} {u v : Tile (n+1) N → ℝ}
variable {H η L ε J : ℝ}

def cutBound (n N : ℕ) (R L ε H η J : ℝ) :=
  (2*R)^(n+1) * (L * meanDist (n+1) (R/N) + ε) +
  (2*R)^n * ((H * meanDist n (R/N) + η) * J)

theorem cut_uniform (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (hg : Measurable g)
    (hf : IntegrableOn (piece i g a b) (box (n+1) R))
    (hj : 0 ≤ J) (hgap : ∀ j, |u j - v j| ≤ J)
    (ht : ∀ k, ∀ᵐ z ∂volume.restrict (cell R k),
      |g z - t k| ≤ H * dist z (center R k) + η)
    (ha : ∀ j, ∀ᵐ x ∂volume.restrict (cell R j),
      |a x - u j| ≤ L * dist x (center R j) + ε)
    (hb : ∀ j, ∀ᵐ x ∂volume.restrict (cell R j),
      |b x - v j| ≤ L * dist x (center R j) + ε) :
    |(∫ x in box (n+1) R, piece i g a b x) - cutRule i R t u v| ≤
      cutBound n N R L ε H η J := by
  have h := cut_weighted hr hn i hg hf (H:=fun _ => H) (η:=fun _ => η)
    (L:=fun _ => L) (e:=fun _ => ε) (J:=fun _ => J) (fun _ => hj) hgap ht ha hb
  rwa [midpoint_const _ hn,midpoint_const _ hn] at h

/-- A Lipschitz condition on a cube and errors at its tags imply all
cell estimates needed by the cut rule. -/
theorem local_lip (hr : 0 < R) (hn : 0 < N)
    (hg : ∀ z ∈ closedBall 0 R, ∀ w ∈ closedBall 0 R, |g z - g w| ≤ H*dist z w)
    (ht : ∀ k, |g (center R k) - t k| ≤ η) :
    ∀ k, ∀ᵐ z ∂volume.restrict (cell R k), |g z - t k| ≤ H * dist z (center R k) + η := by
  intro k
  have sub : cell R k ⊆ closedBall 0 R := (cell_subset hr k).trans (box_in_ball hr.le)
  filter_upwards [ae_restrict_mem (cell_measurable R k)] with z hz
  exact (abs_sub_le _ (g (center R k)) _).trans
    (add_le_add (hg z (sub hz) _ (sub (center_mem hr hn k))) (ht k))

theorem cut_lipschitz (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (hg : Measurable g)
    (hl : 0 ≤ L) (hj : 0 ≤ J) (hgap : ∀ j, |u j - v j| ≤ J)
    (hs : ∀ z ∈ closedBall 0 R, ∀ w ∈ closedBall 0 R, |g z - g w| ≤ H*dist z w)
    (ha : ∀ x ∈ closedBall 0 R, ∀ y ∈ closedBall 0 R, |a x - a y| ≤ L*dist x y)
    (hb : ∀ x ∈ closedBall 0 R, ∀ y ∈ closedBall 0 R, |b x - b y| ≤ L*dist x y)
    (ht : ∀ k, |g (center R k) - t k| ≤ η)
    (hu : ∀ j, |a (center R j) - u j| ≤ ε)
    (hv : ∀ j, |b (center R j) - v j| ≤ ε) :
    |(∫ x in closedBall 0 R, piece i g a b x) - cutRule i R t u v| ≤
      cutBound n N R L ε H η J := by
  rw [← setIntegral_congr_set (f:=piece i g a b) (box_ball _ hr.le)]
  have hf := piece_int i hg (lipschitz_int hl ha) (lipschitz_int hl hb)
  exact cut_uniform hr hn i hg (hf.mono_set (box_in_ball hr.le)) hj hgap
    (local_lip hr hn hs ht) (local_lip hr hn ha hu) (local_lip hr hn hb hv)

theorem cut_univ (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (hg : Measurable g)
    (hz : ∀ x ∉ closedBall 0 R, piece i g a b x = 0)
    (hl : 0 ≤ L) (hj : 0 ≤ J) (hgap : ∀ j, |u j - v j| ≤ J)
    (hs : ∀ z ∈ closedBall 0 R, ∀ w ∈ closedBall 0 R, |g z - g w| ≤ H*dist z w)
    (ha : ∀ x ∈ closedBall 0 R, ∀ y ∈ closedBall 0 R, |a x - a y| ≤ L*dist x y)
    (hb : ∀ x ∈ closedBall 0 R, ∀ y ∈ closedBall 0 R, |b x - b y| ≤ L*dist x y)
    (ht : ∀ k, |g (center R k) - t k| ≤ η)
    (hu : ∀ j, |a (center R j) - u j| ≤ ε)
    (hv : ∀ j, |b (center R j) - v j| ≤ ε) :
    |(∫ x, piece i g a b x) - cutRule i R t u v| ≤ cutBound n N R L ε H η J := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact cut_lipschitz hr hn i hg hl hj hgap hs ha hb ht hu hv

/-- For an axis-aligned planar jump of any height, including off-grid
heights, the two constant states are integrated exactly for every N. -/
theorem planar_exact (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (s c d : ℝ) :
    (∫ x in closedBall 0 R, piece i (fun _ => s) (fun _ => c) (fun _ => d) x) =
      cutRule (N:=N) i R (fun _ => s) (fun _ => c) (fun _ => d) := by
  have h := cut_lipschitz (N:=N) (g:=fun _ => s) (a:=fun _ => c) (b:=fun _ => d)
    (t:=fun _ => s) (u:=fun _ => c) (v:=fun _ => d)
    (L:=0) (H:=0) (η:=0) (ε:=0) hr hn i measurable_const le_rfl
    (abs_nonneg (c-d)) (fun _ => le_rfl)
    (by intros; simp) (by intros; simp) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp)
  simpa [cutBound,sub_eq_zero] using h

end Graph

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Graph

def edgeQ (r : ℚ) (N k : ℕ) := -r + k * (2*r/N)
def depthQ (r : ℚ) (j : Fin N) (s : ℚ) :=
  max 0 (min (edgeQ r N (j.val+1)) s - edgeQ r N j)

def cutRuleQ (i : Fin (n+1)) (r : ℚ) (t : Tile n N → ℚ) (u v : Tile (n+1) N → ℚ) :=
  ∑ j, (weightQ (n+1) N r * v j +
    weightQ n N r * depthQ r (j i) (t (col i j)) * (u j - v j))

def meanDistQ (n : ℕ) (r : ℚ) := (n:ℚ)/(n+1)*r

def cutBoundQ (n N : ℕ) (r L ε H η J : ℚ) :=
  (2*r)^(n+1) * (L * meanDistQ (n+1) (r/N) + ε) +
  (2*r)^n * ((H * meanDistQ n (r/N) + η) * J)

def cutWeightedQ (r : ℚ) (L e : Tile (n+1) N → ℚ) (H η J : Tile n N → ℚ) :=
  midpointQ r (fun j => L j * meanDistQ (n+1) (r/N) + e j) +
  midpointQ r (fun k => (H k * meanDistQ n (r/N) + η k) * J k)

/-- Evaluate the graph at transverse centres and both traces at cell centres. -/
def cutEstimateQ (i : Fin (n+1)) (r : ℚ) (N : ℕ) (s : (Fin n → ℚ) → ℚ)
    (a b : (Fin (n+1) → ℚ) → ℚ) :=
  cutRuleQ (N:=N) i r (fun k => s (centerQ r k)) (fun j => a (centerQ r j))
    (fun j => b (centerQ r j))

theorem edge_cast (r : ℚ) (N k : ℕ) : (edgeQ r N k:ℝ) = edge r N k := by
  simp [edgeQ,edge,step]

theorem depth_cast (r : ℚ) (j : Fin N) (s : ℚ) : (depthQ r j s:ℝ) = depth r j s := by
  simp [depthQ,depth,lo,hi,edge_cast]

theorem cutRule_cast (i : Fin (n+1)) (r : ℚ) (t : Tile n N → ℚ) (u v : Tile (n+1) N → ℚ) :
    (cutRuleQ i r t u v:ℝ) =
      cutRule i r (fun k => (t k:ℝ)) (fun j => (u j:ℝ)) (fun j => (v j:ℝ)) := by
  simp [cutRuleQ,cutRule,weight_cast,depth_cast]

theorem meanDist_cast (n : ℕ) (r : ℚ) : (meanDistQ n r:ℝ) = meanDist n r := by
  simp [meanDistQ,meanDist]

theorem cutBound_cast (n N : ℕ) (r L ε H η J : ℚ) : (cutBoundQ n N r L ε H η J:ℝ) =
    cutBound n N r L ε H η J := by
  simp [cutBoundQ,cutBound,meanDist_cast]

theorem cutWeighted_cast (r : ℚ) (L e : Tile (n+1) N → ℚ) (H η J : Tile n N → ℚ) :
    (cutWeightedQ r L e H η J:ℝ) =
      midpoint r (fun j => (L j:ℝ) * meanDist (n+1) (r/N) + e j) +
      midpoint r (fun k => ((H k:ℝ) * meanDist n (r/N) + η k) * J k) := by
  simp [cutWeightedQ,midpoint_cast,meanDist_cast]

variable {r : ℚ} {a b : Space (n+1) → ℝ} {g : Space n → ℝ}

theorem cut_rational_weighted (hr : 0 < r) (hn : 0 < N) (i : Fin (n+1)) (hg : Measurable g)
    {t H η J : Tile n N → ℚ} {u v L e : Tile (n+1) N → ℚ}
    (hf : IntegrableOn (piece i g a b) (box (n+1) r))
    (hj : ∀ k, 0 ≤ J k) (hgap : ∀ j, |u j - v j| ≤ J (col i j))
    (ht : ∀ k, ∀ᵐ z ∂volume.restrict (cell r k),
      |g z - (t k:ℝ)| ≤ (H k:ℝ) * dist z (center r k) + η k)
    (ha : ∀ j, ∀ᵐ x ∂volume.restrict (cell r j),
      |a x - (u j:ℝ)| ≤ (L j:ℝ) * dist x (center r j) + e j)
    (hb : ∀ j, ∀ᵐ x ∂volume.restrict (cell r j),
      |b x - (v j:ℝ)| ≤ (L j:ℝ) * dist x (center r j) + e j) :
    |(∫ x in box (n+1) r, piece i g a b x) - (cutRuleQ i r t u v:ℝ)| ≤
      (cutWeightedQ r L e H η J:ℝ) := by
  rw [cutRule_cast,cutWeighted_cast]
  refine cut_weighted (Rat.cast_pos.mpr hr) hn i hg hf (J:=fun k => J k)
    (L:=fun j => L j) (e:=fun j => e j) (H:=fun k => H k) (η:=fun k => η k)
    (fun k => Rat.cast_nonneg.mpr (hj k)) (fun j => ?_) ht ha hb
  dsimp only
  exact_mod_cast hgap j

variable {L ε H η J : ℚ} {s : (Fin n → ℚ) → ℚ} {u v : (Fin (n+1) → ℚ) → ℚ}

theorem cut_rational (hr : 0 < r) (hn : 0 < N) (i : Fin (n+1)) (hg : Measurable g)
    (hl : 0 ≤ L) (hj : 0 ≤ J)
    (hgap : ∀ j : Tile (n+1) N, |u (centerQ r j) - v (centerQ r j)| ≤ J)
    (hs : ∀ z ∈ closedBall 0 r, ∀ w ∈ closedBall 0 r, |g z - g w| ≤ (H:ℝ)*dist z w)
    (ha : ∀ x ∈ closedBall 0 r, ∀ y ∈ closedBall 0 r, |a x - a y| ≤ (L:ℝ)*dist x y)
    (hb : ∀ x ∈ closedBall 0 r, ∀ y ∈ closedBall 0 r, |b x - b y| ≤ (L:ℝ)*dist x y)
    (ht : ∀ k : Tile n N, |g (toSpace (centerQ r k)) - (s (centerQ r k):ℝ)| ≤ η)
    (hu : ∀ j : Tile (n+1) N, |a (toSpace (centerQ r j)) - (u (centerQ r j):ℝ)| ≤ ε)
    (hv : ∀ j : Tile (n+1) N, |b (toSpace (centerQ r j)) - (v (centerQ r j):ℝ)| ≤ ε) :
    |(∫ x in closedBall 0 r, piece i g a b x) - (cutEstimateQ i r N s u v:ℝ)| ≤
      (cutBoundQ n N r L ε H η J:ℝ) := by
  rw [cutEstimateQ,cutRule_cast,cutBound_cast]
  simp only [center_cast] at ht hu hv
  refine cut_lipschitz (Rat.cast_pos.mpr hr) hn i hg (Rat.cast_nonneg.mpr hl)
    (Rat.cast_nonneg.mpr hj) (fun j => ?_) hs ha hb ht hu hv
  exact_mod_cast hgap j

end Graph

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Graph

/-- Resolution-independent part of the bound, for a fixed gap budget. -/
def cutNoiseQ (n : ℕ) (r ε η J : ℚ) :=
  (2*r)^(n+1) * ε + (2*r)^n * (η*J)

def cutSlopeQ (n : ℕ) (r L H J : ℚ) :=
  (2*r)^(n+1) * (L * meanDistQ (n+1) r) + (2*r)^n * (H * meanDistQ n r * J)

def cutCountQ (n : ℕ) (r L ε H η J τ : ℚ) :=
  ⌊cutSlopeQ n r L H J / (τ - cutNoiseQ n r ε η J)⌋₊ + 1

theorem cutCount_pos (n : ℕ) (r L ε H η J τ : ℚ) : 0 < cutCountQ n r L ε H η J τ :=
  Nat.succ_pos _

theorem cut_decomp (n N : ℕ) (r L ε H η J : ℚ) :
    cutBoundQ n N r L ε H η J = cutSlopeQ n r L H J / N + cutNoiseQ n r ε η J := by
  unfold cutBoundQ cutSlopeQ cutNoiseQ meanDistQ
  ring

/-- For fixed data budgets, this is exactly the least positive number
of subdivisions per axis giving a strict certificate below the target.
No optimality among other graph algorithms is asserted. -/
theorem cutCount_iff (n : ℕ) {r L ε H η J τ : ℚ}
    (hr : 0 < r) (hn : 0 < N) (hl : 0 ≤ L) (hh : 0 ≤ H) (hj : 0 ≤ J) :
    cutBoundQ n N r L ε H η J < τ ↔
      cutNoiseQ n r ε η J < τ ∧ cutCountQ n r L ε H η J τ ≤ N := by
  have h : 0 < (N:ℚ) := by positivity
  have hs : 0 ≤ cutSlopeQ n r L H J := by unfold cutSlopeQ meanDistQ; positivity
  rw [cut_decomp]
  by_cases ht : cutNoiseQ n r ε η J < τ
  · rw [and_iff_right ht,cutCountQ,Nat.add_one_le_iff,
      Nat.floor_lt (div_nonneg hs (sub_pos.mpr ht).le),div_lt_iff₀ (sub_pos.mpr ht),
      ← lt_sub_iff_add_lt,div_lt_iff₀ h,mul_comm _ (N:ℚ)]
  have he := le_add_of_nonneg_left (a:=cutNoiseQ n r ε η J) (div_nonneg hs h.le)
  exact iff_of_false (not_lt.mpr ((not_lt.mp ht).trans he)) (fun hc => ht hc.1)

theorem cutCount_spec (n : ℕ) {r L ε H η J τ : ℚ}
    (hr : 0 < r) (hl : 0 ≤ L) (hh : 0 ≤ H) (hj : 0 ≤ J)
    (ht : cutNoiseQ n r ε η J < τ) :
    cutBoundQ n (cutCountQ n r L ε H η J τ) r L ε H η J < τ :=
  (cutCount_iff n hr (cutCount_pos _ _ _ _ _ _ _ _) hl hh hj).mpr ⟨ht,le_rfl⟩

end Graph

end Kasumi.Quadrature

end

#print axioms Kasumi.Quadrature.Graph.proj_meas
#print axioms Kasumi.Quadrature.Graph.proj_cell
#print axioms Kasumi.Quadrature.Graph.proj_center
#print axioms Kasumi.Quadrature.Graph.proj_box
#print axioms Kasumi.Quadrature.Graph.snap_bound
#print axioms Kasumi.Quadrature.Graph.address_iff
#print axioms Kasumi.Quadrature.Graph.snap_iff
#print axioms Kasumi.Quadrature.Graph.column_meas
#print axioms Kasumi.Quadrature.Graph.column_eq
#print axioms Kasumi.Quadrature.Graph.stair_meas
#print axioms Kasumi.Quadrature.Graph.stair_eq
#print axioms Kasumi.Quadrature.Graph.stair_iff
#print axioms Kasumi.Quadrature.Graph.ins_same
#print axioms Kasumi.Quadrature.Graph.proj_ins
#print axioms Kasumi.Quadrature.Graph.lower_meas
#print axioms Kasumi.Quadrature.Graph.changed_meas
#print axioms Kasumi.Quadrature.Graph.fibre
#print axioms Kasumi.Quadrature.Graph.fibre_volume
#print axioms Kasumi.Quadrature.Graph.volume_bound
#print axioms Kasumi.Quadrature.Graph.stair_bound
#print axioms Kasumi.Quadrature.Graph.slice_set
#print axioms Kasumi.Quadrature.Graph.slice_volume
#print axioms Kasumi.Quadrature.Graph.column_slice
#print axioms Kasumi.Quadrature.Graph.piece_eq
#print axioms Kasumi.Quadrature.Graph.piece_int
#print axioms Kasumi.Quadrature.Graph.trace_int
#print axioms Kasumi.Quadrature.Graph.cut_value
#print axioms Kasumi.Quadrature.Graph.height_cell
#print axioms Kasumi.Quadrature.Graph.height_error
#print axioms Kasumi.Quadrature.Graph.changed_bound
#print axioms Kasumi.Quadrature.Graph.decision_error
#print axioms Kasumi.Quadrature.Graph.region_meas
#print axioms Kasumi.Quadrature.Graph.charge_cell
#print axioms Kasumi.Quadrature.Graph.region_bound
#print axioms Kasumi.Quadrature.Graph.charge_bound
#print axioms Kasumi.Quadrature.Graph.cut_weighted
#print axioms Kasumi.Quadrature.Graph.snapped_value
#print axioms Kasumi.Quadrature.Graph.ordinary_weighted
#print axioms Kasumi.Quadrature.Graph.cut_uniform
#print axioms Kasumi.Quadrature.Graph.local_lip
#print axioms Kasumi.Quadrature.Graph.cut_lipschitz
#print axioms Kasumi.Quadrature.Graph.cut_univ
#print axioms Kasumi.Quadrature.Graph.planar_exact
#print axioms Kasumi.Quadrature.Graph.edge_cast
#print axioms Kasumi.Quadrature.Graph.depth_cast
#print axioms Kasumi.Quadrature.Graph.cutRule_cast
#print axioms Kasumi.Quadrature.Graph.meanDist_cast
#print axioms Kasumi.Quadrature.Graph.cutBound_cast
#print axioms Kasumi.Quadrature.Graph.cutWeighted_cast
#print axioms Kasumi.Quadrature.Graph.cut_rational_weighted
#print axioms Kasumi.Quadrature.Graph.cut_rational
#print axioms Kasumi.Quadrature.Graph.cutCount_pos
#print axioms Kasumi.Quadrature.Graph.cut_decomp
#print axioms Kasumi.Quadrature.Graph.cutCount_iff
#print axioms Kasumi.Quadrature.Graph.cutCount_spec
