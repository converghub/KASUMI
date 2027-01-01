import bath_prefix
import bath_piston
import bath_amplification

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release
variable {d : Branch} {β t : ℝ} {q : ℝ → ℝ} {u v : Flow}

/-- Stopping the stability estimate at the observation time excludes
future pressure work. Each positive gain therefore sees a strict drop. -/
theorem rate_drop (hβ : β ∈ slab) (h : Piston d β q u) (k : Experiment d β v)
    (ht : t ∈ slab) :
    coeff d β v t - relaxation d β q u t ∈
      Icc (β * kinetic q t/128) (7*β * kinetic q t/128) := by
  have he := abs_le.mp (input_prefix (mix_range d) hβ (packet_fits _) h.rays k ht (work_input hβ h ht))
  rw [actual_rate hβ k ht,(piston_uncapped hβ h ht).2,heat_split]
  unfold temp heatIn
  constructor <;> linarith only [mul_le_mul_of_nonneg_left he.1 hβ.1,
    mul_le_mul_of_nonneg_left he.2 hβ.1]

theorem clock_drop (hβ : β ∈ Ioc (0:ℝ) 1) (h : Piston d β q u) (k : Experiment d β v)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    clockK (net (shockInput d) q) β u t < clockK (shockInput d) β v t := by
  have hr : β ∈ slab := ⟨hβ.1.le,hβ.2⟩
  have hs : t ∈ slab := ⟨ht.1.le,ht.2⟩
  have hp : 0 < q t := by
    have := solid_output_pos d
    have := ht.1
    exact lt_of_lt_of_le (by positivity) (piston_floor hr h hs).1
  rw [clock_eq _ _ _ hs,clock_eq _ _ _ hs]
  exact sub_pos.mp (lt_of_lt_of_le (by
    have := hβ.1
    unfold kinetic
    positivity) (rate_drop hr h k hs).1)

theorem material_curl_drop (hβ : β ∈ Ioc (0:ℝ) 1) (h : Piston d β q u)
    (k : Experiment d β v) :
    deriv (sectionV v) (originX d) < deriv (sectionV u) (originX d) := by
  have hm := memory_lt (clock_cont k) (clock_cont h.rays) (t := 1/16) (by norm_num)
    (fun _ hs => clock_drop hβ h k ⟨hs.1,by linarith only [hs.2]⟩)
  have hp : 0 < grad3 (1+2*originX d) := by
    unfold grad3
    linarith only [(inside_packet d).1]
  rw [memory_curl ⟨hβ.1.le,hβ.2⟩ k,memory_curl ⟨hβ.1.le,hβ.2⟩ h.rays]
  linarith only [mul_lt_mul_of_pos_right hm hp]

/-- For either side of the shock, the material change reinforces
the geometric decrease in the magnitude of the negative vorticity. -/
theorem spatial_curl_drop (hβ : β ∈ Ioc (0:ℝ) 1) (h : Piston d β q u)
    (k : Experiment d β v) {H : ℝ} (hH : 0 < H) :
    let a := shift q (1/16)
    let r := deriv (sectionV v) (originX d)
    let s := deriv (sectionV u) (originX d)
    0 < (-s)*4*a/(H*(H+4*a)) ∧
      (-s)*4*a/(H*(H+4*a)) < s/(H+4*a) - r/H ∧ s/(H+4*a) < 0 := by
  have hr : β ∈ slab := ⟨hβ.1.le,hβ.2⟩
  have ha := (pressure_motion hr h (t := 1/16) (by norm_num)).2.2.2.2
  have hs : deriv (sectionV u) (originX d) < 0 := by
    linarith only [(thermal_curl hr h.rays).2.2.2.2.2]
  have he := div_lt_div_of_pos_right (material_curl_drop hβ h k) hH
  have hh : 0 < H+4*shift q (1/16) := by positivity
  have hn := neg_pos.mpr hs
  dsimp only
  refine ⟨by positivity,?_,div_neg_of_neg_of_pos hs hh⟩
  apply lt_of_eq_of_lt _ (sub_lt_sub_left he
    (deriv (sectionV u) (originX d)/(H+4*shift q (1/16))))
  field_simp
  ring

end Kasumi.Bath
end
#print axioms Kasumi.Bath.rate_drop
#print axioms Kasumi.Bath.clock_drop
#print axioms Kasumi.Bath.material_curl_drop
#print axioms Kasumi.Bath.spatial_curl_drop
