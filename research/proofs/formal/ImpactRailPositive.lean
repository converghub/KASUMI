import ImpactRailLight

/-! Surface and volume contributions are each strictly positive for
every nonnegative measurement covering one point of the sliding intersection. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side up down)
open Curved (shock)

variable (r : Rig) (f : Profile) (b i j : Bool) (x : X)

variable {r f} {φ : Scalar}

theorem wave_pos : 0 < (wave r f x).shock := by
  unfold wave
  split
  · exact mul_pos one_pos (Crossing.heat_pos f r.p r.D x)
  split
  · exact mul_pos one_pos (shock_pos r false)
  exact mul_pos one_pos (shock_pos r true)

theorem positive_front (h : Sees r φ) : 0 < heats r f φ 0 := by
  rw [shock_integral]
  have hw := (wave_nice r f Flow.Rates.shock (by
    simp only [Curved.waveRate,Flow.physical,Crossing.heat_formula,one_mul]
    exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _)))).comp
      (face_cont (shock r.D))
  have hi := area_able (shock r.D)
    ((nice (continuous_const (y := (2:ℝ)))).mul hw) h.bounded h.compact
  apply (integral_pos_iff_support_of_nonneg (fun y =>
    mul_nonneg (mul_nonneg zero_le_two (wave_pos _).le) (h.nonneg _)) hi).mpr
  obtain ⟨y,hy⟩ := along_shock h
  apply Measure.measure_pos_of_mem_nhds volume (x := y)
  filter_upwards [hy] with z hz
  exact (mul_pos (mul_pos zero_lt_two (wave_pos _)) hz).ne'

theorem seam_nonneg (h : Sees r φ) (k : Bool) (z : Vec) :
    0 ≤ 2 * frictionHeat r k * cutTrace r k φ (face (plane 1) z) :=
  mul_nonneg (mul_nonneg zero_le_two (friction_pos_layer r k).le)
    (indicator_nonneg (fun y _ => h.nonneg y) _)

theorem positive_slip (h : Sees r φ) : 0 < heats r f φ 4 := by
  rw [slip_integral]
  refine add_pos_of_pos_of_nonneg ?_ (integral_nonneg (seam_nonneg h true))
  have hi := area_able (plane 1)
    (nice (continuous_const (y := 2 * frictionHeat r false)))
    (h.bounded.restrict (side_open (shock r.D) (-1)).measurableSet)
    (support_indicator h.compact _)
  apply (integral_pos_iff_support_of_nonneg (seam_nonneg h false) hi).mpr
  obtain ⟨y,hy⟩ := along_seam h
  apply Measure.measure_pos_of_mem_nhds volume (x := y)
  filter_upwards [hy] with z hz
  exact (mul_pos (mul_pos zero_lt_two (friction_pos_layer r false)) hz).ne'

theorem selected (hy : 0 < x 2) (hz : if b then 1 < x 2 else x 2 < 1) :
    ∃ l, select (mesh r f) x = layers r b l := by
  rw [mesh,select]
  have ht (l : Bool) : select (stack r f l) x = layers r b l := by
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hz
    · simp [stack,top,select,plane_level,sub_nonpos,not_le.mpr hy,hz.le]
    simp [stack,top,select,plane_level,sub_nonpos,not_le.mpr hy,not_le.mpr hz]
  split
  · exact ⟨false,ht _⟩
  exact ⟨true,ht _⟩

theorem positive_bulk (h : Sees r φ) (V : Flow.State Bool → Scalar)
    (hn : Every (fun m => Nice (V m)) (mesh r f))
    (hz : ∀ k y, V (air r k f) y = 0)
    (hv : ∀ l k y, y ∈ domain r.d → 0 ≤ V (layers r l k) y)
    (hp : ∀ k y, y ∈ domain r.d → 0 < y 2 → 0 < V (layers r b k) y) :
    0 < Flow.component (mesh r f) V φ := by
  have hi := volume_able (select_nice hn) h.bounded h.compact
  have he (z : X) : 0 ≤ V (select (mesh r f) z) z * φ z := by
    by_cases h0 : φ z = 0
    · simp [h0]
    have ha := h.physical (show z ∈ Function.support φ from h0)
    exact mul_nonneg (every_select (regions r f (P := fun m => 0 ≤ V m z)
      (fun k => (hz k z).ge) (fun l k => hv l k z ha)) z) (h.nonneg _)
  apply (integral_pos_iff_support_of_nonneg he hi).mpr
  obtain ⟨y,hy⟩ := along_layer h b
  apply Measure.measure_pos_of_mem_nhds volume (x := y)
  filter_upwards [hy] with z hz'
  obtain ⟨k,hk⟩ := selected (r := r) (f := f) b z hz'.2.1 hz'.2.2
  change V (select (mesh r f) z) z * φ z ≠ 0
  rw [hk]
  exact (mul_pos (hp k z (h.physical hz'.1.ne') hz'.2.1) hz'.1).ne'

theorem positive_drag (h : Sees r φ) : 0 < heats r f φ 1 :=
  positive_bulk false h Coupled.drag (drag_nice r f) (fun k y => (air_rates r f k y).1)
    (fun l k y _ => (drag_pos r l k y).le) (fun k y _ _ => drag_pos r false k y)

theorem positive_loss (h : Sees r φ) :
    0 < Flow.component (mesh r f) (fun m => Coupled.loss m b) φ := by
  refine positive_bulk b h _ (loss_nice r f b) (fun k y => (air_rates r f k y).2.1 b)
    (fun l k y hy => ?_) (fun k y => loss_pos r b k y)
  rw [layer_loss]
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (density_pos r k).le)
      (visc_pos r.d l y hy).le) (sq_nonneg _)
  exact le_rfl

theorem positive (h : Sees r φ) (l : Fin 5) : 0 < heats r f φ l := by
  fin_cases l
  · exact positive_front h
  · exact positive_drag h
  · exact positive_loss false h (f := f)
  · exact positive_loss true h (f := f)
  exact positive_slip h

theorem intersection (hp : Test φ) (hn : 0 ≤ φ) (hs : Function.support φ ⊆ domain r.d)
    (t z : ℝ) (ht : 0 < φ (junction r t z)) :
    reading r f φ - work r f φ = ∑ l, heats r f φ l ∧
      (∀ l, 0 < heats r f φ l) ∧ work r f φ < reading r f φ := by
  have h : Sees r φ := ⟨nice hp.smooth.continuous,hp.cpt,hs,hn,t,z,
    hp.smooth.continuous.continuousAt.eventually (eventually_gt_nhds ht)⟩
  refine ⟨five r f hp hs,positive h,sub_pos.mp ?_⟩
  rw [five r f hp hs]
  exact Finset.sum_pos (fun l _ => positive h l) Finset.univ_nonempty

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.wave_pos
#print axioms Kasumi.Impact.Atlas.Rail.positive_front
#print axioms Kasumi.Impact.Atlas.Rail.seam_nonneg
#print axioms Kasumi.Impact.Atlas.Rail.positive_slip
#print axioms Kasumi.Impact.Atlas.Rail.selected
#print axioms Kasumi.Impact.Atlas.Rail.positive_bulk
#print axioms Kasumi.Impact.Atlas.Rail.positive_drag
#print axioms Kasumi.Impact.Atlas.Rail.positive_loss
#print axioms Kasumi.Impact.Atlas.Rail.positive
#print axioms Kasumi.Impact.Atlas.Rail.intersection
