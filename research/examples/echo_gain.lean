import echo_advance

noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath


variable {d : Program} {w : History} {c : Release.Branch} {β t : ℝ} {u : Flow}

theorem generation_form {a : ℝ} (ha : 2 ≤ a) :
    generation a = (a^2 - 7*a/6 + echo a/2)/256 := by
  have h : 0 < 1+2*a := by linarith
  rw [generation_eq]
  unfold echo
  field_simp
  ring

theorem generation_slope {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 4) :
    generation b - generation a ∈ Icc (0.011*(b-a)) (0.029*(b-a)) := by
  have hh := echo_increment (by linarith only [ha] : 0 ≤ a) hab
  rw [generation_form ha,generation_form (ha.trans hab)]
  have hl := mul_le_mul_of_nonneg_right (show 4 ≤ b+a by linarith) (sub_nonneg.mpr hab)
  have hr := mul_le_mul_of_nonneg_right (show b+a ≤ 8 by linarith) (sub_nonneg.mpr hab)
  constructor <;> linarith only [hl,hr,hab,hh.1,hh.2]

theorem net_generation (d : Program) (w : History) {s : ℝ} (hs : 0 ≤ s) :
    (∫ r in (0:ℝ)..s, generation ((signal d w).a r) - generation (d.base.a r)) ∈
      Icc (0.011*(primitive (signal d w) s - primitive d.base s))
        (0.029*(primitive (signal d w) s - primitive d.base s)) := by
  let a := signal d w
  let b := d.base
  have hh (r : ℝ) := generation_slope (b.range r).1
    (show b.a r ≤ a.a r from le_add_of_nonneg_right (boost_bounds d w _).1) (a.range r).2
  have hi (k : ℝ) := (continuous_const (y := k) |>.mul (a.cont.sub b.cont)).intervalIntegrable 0 s
    (μ := volume)
  have hg := ((generation_cont a).sub (generation_cont b)).intervalIntegrable 0 s (μ := volume)
  have hlo := intervalIntegral.integral_mono_on hs (hi 0.011) hg (fun r _ => (hh r).1)
  have hup := intervalIntegral.integral_mono_on hs hg (hi 0.029) (fun r _ => (hh r).2)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (a.cont.intervalIntegrable _ _) (b.cont.intervalIntegrable _ _)] at hlo hup
  exact ⟨hlo,hup⟩

/-- Shifting the incident foot removes part of the original loss. The
positive change on the common interval strictly dominates this loss. -/
theorem heat_per_advance (d : Program) (w : History) (ht : t ∈ slab) :
    let Δ := front (signal d w) t - front d.base t
    shock (signal d w) t - shock d.base t ∈ Icc (0.01*Δ) (0.109*Δ) := by
  let p := foot (signal d w) 1 t
  let r := foot d.base 1 t
  have hp : 0 ≤ p := (foot_mem (signal d w) zero_le_one ht).1
  have hpr : p ≤ r := earlier d w zero_le_one t
  have hi := net_generation d w hp
  rw [intervalIntegral.integral_sub ((generation_cont _).intervalIntegrable _ _)
    ((generation_cont _).intervalIntegrable _ _)] at hi
  have hj := (generation_cont d.base).intervalIntegrable p r (μ := volume)
  have hk := intervalIntegral.integral_add_adjacent_intervals
    ((generation_cont d.base).intervalIntegrable 0 p (μ := volume)) hj
  have hl := intervalIntegral.integral_mono_on hpr (intervalIntegrable_const (c := (0.007:ℝ))) hj
    (fun x _ => (generation_range (d.base.range x)).1)
  have hu := intervalIntegral.integral_mono_on hpr hj (intervalIntegrable_const (c := (0.023:ℝ)))
    (fun x _ => by
      have hc := (generation_slope (d.base.range x).1 (d.top x) (by norm_num)).1
      have h3 : generation 3 ≤ 0.023 := by norm_num [generation_eq,echo]
      linarith only [hc,h3,d.top x])
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  have hb := intervalIntegral.integral_mono_on hpr (d.base.cont.intervalIntegrable _ _ (μ := volume))
    (intervalIntegrable_const (c := (3:ℝ))) (fun x _ => d.top x)
  rw [intervalIntegral.integral_const,smul_eq_mul,← intervalIntegral.integral_interval_sub_left
    (d.base.cont.intervalIntegrable 0 r) (d.base.cont.intervalIntegrable 0 p)] at hb
  change primitive d.base r - primitive d.base p ≤ _ at hb
  have he := (primitive_increment d.base hpr).1
  have ha : t - primitive (signal d w) p = p := incident_front _ _
  have hf : t - primitive d.base r = r := incident_front _ _
  dsimp only [shock,front]
  constructor <;> linarith! only [hi.1,hi.2,hk,hl,hu,hb,he,ha,hf]

theorem terminal_gain (hβ : β ∈ slab) (h : Experiment d c β w u) :
    d.gain*0.00000000011 ≤ shock (signal d w) 1 - shock d.base 1 := by
  linarith only [advanced_front hβ h,
    (heat_per_advance d w (t := 1) ⟨zero_le_one,le_rfl⟩).1]

theorem onset (hβ : β ∈ slab) (h : Experiment d c β w u)
    (hg : 0 < d.gain) (ht : t ∈ slab) :
    front d.base t < front (signal d w) t ↔ clock d.base 1 lag < t := by
  let r := foot d.base 1 t
  let p := foot (signal d w) 1 t
  have hr : clock d.base 1 r = t := clock_foot _ zero_le_one _
  have hp : clock (signal d w) 1 p = t := clock_foot _ zero_le_one _
  have he : clock (signal d w) 1 r = t + sheetIntegral d w (r-lag) := by
    unfold clock at hr ⊢
    rw [sheet_primitive]
    linarith only [hr]
  have hf : t - front d.base t = r := incident_front _ _
  have ha : t - front (signal d w) t = p := incident_front _ _
  constructor
  · intro hs
    by_contra! hz
    have hl := (clock_strict d.base zero_le_one).le_iff_le.mp (hr.le.trans hz)
    rw [sheet_zero d w (sub_nonpos.mpr hl),add_zero] at he
    have hu := (clock_strict (signal d w) zero_le_one).injective (hp.trans he.symm)
    linarith only [hu,hf,ha,hs]
  · intro hs
    have hl := (clock_strict d.base zero_le_one).lt_iff_lt.mp (hs.trans_le hr.ge)
    have hn : 0 < r - lag := sub_pos.mpr hl
    have hr' : r ≤ t := (foot_mem d.base zero_le_one ht).2
    have hk := sheet_lower hβ h (show r-lag ∈ slab from
      ⟨hn.le,by unfold lag; linarith only [hr',ht.2]⟩)
    have hi : 0 < sheetIntegral d w (r-lag) := lt_of_lt_of_le (by positivity) hk
    have hc := (clock_strict (signal d w) zero_le_one).lt_iff_lt.mp
      (show clock (signal d w) 1 p < clock (signal d w) 1 r by rw [hp,he]; exact lt_add_of_pos_right _ hi)
    linarith only [hc,hf,ha]

end Kasumi.Echo
end
#print axioms Kasumi.Echo.generation_form
#print axioms Kasumi.Echo.generation_slope
#print axioms Kasumi.Echo.net_generation
#print axioms Kasumi.Echo.heat_per_advance
#print axioms Kasumi.Echo.terminal_gain
#print axioms Kasumi.Echo.onset
