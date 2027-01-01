import bath_heat

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release

variable {d : Branch} {u v : Flow} {e : ℝ}

theorem thermal_source (h : Experiment d 1 u) (c : Experiment d 0 v)
    (i : Idx) {t : ℝ} (ht : t ∈ slab) (x : ℝ) :
    drive 1 (shockInput d) packet u i t x - drive 0 (shockInput d) packet v i t x =
      source (fun _ => 1/32) (u-v) i t x + source (fun s => temp d u s/32) u i t x := by
  have ha := actual_rate (by norm_num [slab]) h ht
  have hb := actual_rate (by norm_num [slab]) c ht
  unfold coeff at ha hb
  simp only [drive,source,Pi.sub_apply,ha,hb]
  ring

theorem bulk_difference (h : Experiment d 1 u) (c : Experiment d 0 v)
    (i : Idx) {t : ℝ} (ht : t ∈ slab) (x : ℝ) :
    let j := flipRay i
    let a := u i t x - u j t (1-x)
    let z := v i t x - v j t (1-x)
    bulk (coeff d 1 u) u i t x - bulk (coeff d 0 v) v i t x =
      temp d u t/32*a^2 + (a-z)*(a+z)/32 := by
  dsimp only [bulk]
  rw [actual_rate (by norm_num [slab]) h ht,actual_rate (by norm_num [slab]) c ht]
  ring

theorem drive_margin (h : Experiment d 1 u) (c : Experiment d 0 v) :
    Controlled (drive 1 (shockInput d) packet u - drive 0 (shockInput d) packet v) (1/4) := by
  intro i t ht x hx
  exact (abs_sub _ _).trans ((add_le_add (bounded_drive (by norm_num [slab]) h i t ht x hx)
    (bounded_drive (by norm_num [slab]) c i t ht x hx)).trans (by norm_num))

theorem water_jump (h : Experiment d 1 u) {t : ℝ} (ht : t ∈ Icc (1/8:ℝ) (1/4)) :
    7/32 ≤ u 3 t (1-t) - u 2 t t := by
  have ha : t ∈ slab := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hs : (1:ℝ) ∈ slab := by norm_num [slab]
  have h₁ := (abs_le.mp (foot hs h 2 ha (x := t) ⟨le_rfl,ha.2⟩)).2
  have h₂ := (abs_le.mp (foot hs h 3 ha (x := 1-t)
    ⟨by linarith only [ht.2],by linarith only [ha.1]⟩)).1
  change -(t/8) ≤ u 3 t (1-t) - pulse (1-t-t) at h₂
  have hp : 9/32 ≤ pulse (1-t-t) := by
    have hh : (9/32:ℝ) = pulse (3/4) := by norm_num [pulse]
    rw [hh]
    exact pulse_order (by norm_num [slab])
      (.inr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩)
  change u 2 t t - pulse (t-t) ≤ t/8 at h₁
  norm_num [pulse] at h₁
  linarith only [h₁,h₂,ht.2,hp]

def WaterClose (u v : Flow) (e : ℝ) :=
  ∀ t ∈ Icc (1/8:ℝ) (1/4), |u 2 t t-v 2 t t| ≤ e ∧ |u 3 t (1-t)-v 3 t (1-t)| ≤ e

theorem drive_lower (h : Experiment d 1 u) (c : Experiment d 0 v) (he : WaterClose u v e)
    {t : ℝ} (ht : t ∈ Icc (1/8:ℝ) (1/4)) :
    7*shockInput d (1/8)/1024-e/16 ≤
      drive 1 (shockInput d) packet u 2 t t - drive 0 (shockInput d) packet v 2 t t := by
  have ha : t ∈ slab := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hw := water_jump h ht
  have hq := (shockInput_mono d ht.1).trans (temp_range (by norm_num [slab]) h ha).1
  have hh := mul_le_mul hq hw (by norm_num) (by linarith only [hq,shockInput_pos d (show (0:ℝ)<1/8 by norm_num)])
  rw [thermal_source h c 2 ha]
  simp only [source,show flipRay 2 = 3 from rfl,Pi.sub_apply]
  linarith only [hh,(abs_le.mp (he t ht).1).2,(abs_le.mp (he t ht).2).1]

/-- A quantitative separation on two water characteristics. Both
experiments see exactly the same incident normal branch. -/
theorem feedback_gap (h : Experiment d 1 u) (c : Experiment d 0 v)
    (he : WaterClose u v e) : 7*shockInput d (1/8)/16448 ≤ e := by
  let q := 7*shockInput d (1/8)/1024-e/16
  let r := ray_diff (run_system h) (run_system c)
  have hl : (0:ℝ) ≤ 1/8 := by norm_num
  have hh : 1/8+1/8 ≤ (1:ℝ) := by norm_num
  have ha := segment_bound (s := 1/8) (x := 1/8) (d := 1/8) (a := q) (c := 1/4)
    r 2 hl hl hl hh hh (by
      intro z hz
      have hw : (1:ℝ)/8 + z ∈ Icc (1/8) (1/4) := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
      have ht : (1:ℝ)/8 + z ∈ slab := ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
      exact ⟨drive_lower h c he hw,(abs_le.mp (drive_margin h c 2 _ ht _ ht)).2⟩)
  simp only [Pi.sub_apply,q,show (1:ℝ)/8+1/8=1/4 by norm_num] at ha
  linarith only [ha.1,(abs_le.mp (he (1/4) (by norm_num)).1).2,
    (abs_le.mp (he (1/8) (by norm_num)).1).1]

theorem distinct (h : Experiment d 1 u) (c : Experiment d 0 v) : ¬Coincide u v := by
  intro he
  have hc : WaterClose u v 0 := by
    intro t ht
    have ha : t ∈ slab := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    rw [he 2 t ha t ha,he 3 t ha _ ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩]
    simp
  linarith only [feedback_gap h c hc,shockInput_pos d (show (0:ℝ)<1/8 by norm_num)]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.thermal_source
#print axioms Kasumi.Bath.bulk_difference
#print axioms Kasumi.Bath.drive_margin
#print axioms Kasumi.Bath.water_jump
#print axioms Kasumi.Bath.drive_lower
#print axioms Kasumi.Bath.feedback_gap
#print axioms Kasumi.Bath.distinct
