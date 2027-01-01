import bath_heat

/-! A local secant estimate in the thermal experiment. The shrinking water
interval contains the moving front at time 1/16. Both backward paths
remain inside the interval at every earlier time. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

def waterV (u : Flow) (t y : ℝ) := speed (u 2 t y) (u 3 t (1-y))

def WaterCone (u : Flow) (r : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) (1/16), ∀ y z : ℝ, 0.8+t ≤ y → z ≤ 0.99-t → y ≤ z →
    u 2 t y-u 2 t z ∈ Icc ((z-y)/32-r) (5*(z-y)+r) ∧
    u 3 t (1-y)-u 3 t (1-z) ∈ Icc ((z-y)/32-r) (5*(z-y)+r)

variable {d : Release.Branch} {β r t y z : ℝ} {u : Flow}

theorem pulse_secant (hy : 0.8 ≤ y) (hz : z ≤ 0.99) (hyz : y ≤ z) :
    pulse y-pulse z ∈ Icc (0.075*(z-y)) (4*(z-y)) := by
  have hb (x : ℝ) (hx : 0.8 ≤ x) (hx' : x ≤ 0.99) :
      x*(1-x) ∈ Icc (0.008:ℝ) 0.25 := by
    refine ⟨?_,by nlinarith only [sq_nonneg (x-1/2)]⟩
    linarith only [mul_le_mul hx (show 0.01 ≤ 1-x by linarith only [hx'])
      (by norm_num) (by linarith only [hx])]
  have ha := hb y hy (hyz.trans hz)
  have hc := hb z (hy.trans hyz) hz
  have hm : 8*(y+z-1)*(y*(1-y)+z*(1-z)) ∈ Icc (0.075:ℝ) 4 := by
    have hl : 4.8 ≤ 8*(y+z-1) := by linarith only [hy,hyz]
    have hh : 8*(y+z-1) ≤ 8 := by linarith only [hz,hyz]
    constructor
    · linarith only [mul_le_mul hl (add_le_add ha.1 hc.1) (by norm_num) (by linarith only [hl])]
    · linarith only [mul_le_mul hh (add_le_add ha.2 hc.2)
        (by linarith only [ha.1,hc.1]) (by norm_num)]
  rw [show pulse y-pulse z = 8*(y+z-1)*(y*(1-y)+z*(1-z))*(z-y) by unfold pulse; ring]
  exact ⟨mul_le_mul_of_nonneg_right hm.1 (sub_nonneg.mpr hyz),
    mul_le_mul_of_nonneg_right hm.2 (sub_nonneg.mpr hyz)⟩

theorem parallel_paths (h : Experiment d β u) (i : Idx)
    (ht : t ∈ slab) (hy : y ∈ Icc t 1) (hz : z ∈ Icc t 1)
    (hf : ∀ s ∈ Icc 0 t,
      |drive β (shockInput d) packet u i s (y-t+s) -
       drive β (shockInput d) packet u i s (z-t+s)| ≤ r) :
    |(u i t y-u i t z) - (packet i (y-t)-packet i (z-t))| ≤ t*r := by
  have ht₀ : (0:ℝ) ∈ slab := ⟨le_rfl,zero_le_one⟩
  have ht₁ : 0+t ≤ 1 := by simpa using ht.2
  have hx {x : ℝ} (h : x ∈ Icc t 1) : x-t ∈ slab :=
    ⟨sub_nonneg.mpr h.1,(sub_le_self _ ht.1).trans h.2⟩
  have hj {x : ℝ} (h : x ∈ Icc t 1) : x-t+t ≤ 1 := by simpa using h.2
  have he {x : ℝ} (hh : x ∈ Icc t 1) :=
    (run_system h).along i 0 ht₀ (x-t) (hx hh) t ht ht₁ (hj hh)
  have hi {x : ℝ} (hh : x ∈ Icc t 1) :=
    (ray_slice ((run_system h).cont i) ht₀ (hx hh) ht₁ (hj hh)).intervalIntegrable_of_Icc
      (μ := volume) ht.1
  have hp := integral_error ht.1 (hi hy) (hi hz) (e := r)
    (fun s hs => by simpa only [zero_add] using hf s hs)
  rw [← he hy,← he hz,sub_zero,zero_add,sub_add_cancel,sub_add_cancel,
    h.initial i _ (hx hy),h.initial i _ (hx hz),sub_sub_sub_comm] at hp
  exact hp

theorem water_drives (hβ : β ∈ slab) (hw : WaterCone u r)
    (ht : t ∈ Icc (0:ℝ) (1/16)) (hy : 0.8+t ≤ y) (hz : z ≤ 0.99-t) (hyz : y ≤ z) :
    |drive β (shockInput d) packet u 2 t y -
     drive β (shockInput d) packet u 2 t z| ≤ (5*(z-y)+r)/8 ∧
    |drive β (shockInput d) packet u 3 t (1-y) -
     drive β (shockInput d) packet u 3 t (1-z)| ≤ (5*(z-y)+r)/8 := by
  obtain ⟨ha,hc⟩ := hw _ ht _ _ hy hz hyz
  have hb (a b : ℝ) (hl : a ∈ Icc ((z-y)/32-r) (5*(z-y)+r))
      (hr : b ∈ Icc ((z-y)/32-r) (5*(z-y)+r)) :
      |coeff d β u t * (a-b)| ≤ (5*(z-y)+r)/8 := by
    have hd : |a-b| ≤ 2*(5*(z-y)+r) := by
      apply abs_le.mpr
      constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2,hyz]
    rw [abs_mul,abs_of_pos (rate_pos hβ d u t)]
    linarith only [mul_le_mul (rate_window hβ (shockInput d) packet u t).2 hd
      (abs_nonneg _) (by norm_num)]
  simp only [drive,source,show flipRay 2 = 3 from rfl,show flipRay 3 = 2 from rfl,
    sub_sub_cancel,← mul_sub]
  rw [sub_sub_sub_comm,sub_sub_sub_comm (u 2 t y)]
  exact ⟨hb _ _ hc ha,hb _ _ ha hc⟩

theorem cone_step (hβ : β ∈ slab) (h : Experiment d β u) (hr : 0 ≤ r)
    (hw : WaterCone u r) : WaterCone u (r/2) := by
  intro t ht y z hy hz hyz
  have h₁ := ht.1
  have h₂ := ht.2
  have ht' : t ∈ slab := ⟨h₁,by linarith only [h₂]⟩
  have hs {s : ℝ} (hh : s ∈ Icc 0 t) : s ∈ Icc (0:ℝ) (1/16) :=
    ⟨hh.1,hh.2.trans h₂⟩
  have ha := parallel_paths (r := (5*(z-y)+r)/8) (y := y) (z := z) h 2 ht'
    ⟨by linarith only [hy],by linarith only [hyz,hz,h₁]⟩
    ⟨by linarith only [hy,hyz],by linarith only [hz,h₁]⟩ (by
      intro s hh
      have he := (water_drives (d := d) (y := y-t+s) (z := z-t+s) hβ hw (hs hh)
        (by linarith only [hy]) (by linarith only [hz,hh.2]) (by linarith only [hyz])).1
      rwa [show z-t+s-(y-t+s)=z-y by ring] at he)
  have hb := parallel_paths (r := (5*(z-y)+r)/8) (y := 1-y) (z := 1-z) h 3 ht'
    ⟨by linarith only [hyz,hz],by linarith only [hy,h₁]⟩
    ⟨by linarith only [hz],by linarith only [hy,hyz,h₁]⟩ (by
      intro s hh
      have he := (water_drives (d := d) (y := y+t-s) (z := z+t-s) hβ hw (hs hh)
        (by linarith only [hy,hh.2]) (by linarith only [hz]) (by linarith only [hyz])).2
      rwa [show z+t-s-(y+t-s)=z-y by ring,show 1-(y+t-s)=1-y-t+s by ring,
        show 1-(z+t-s)=1-z-t+s by ring] at he)
  have hm := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ (5*(z-y)+r)/8 by linarith only [hyz,hr])
  have est {a c x w : ℝ}
      (hf : |a-c-(pulse x-pulse w)| ≤ t*((5*(z-y)+r)/8))
      (hl : 0.8 ≤ x) (hu : w ≤ 0.99) (he : w-x=z-y) :
      a-c ∈ Icc ((z-y)/32-r/2) (5*(z-y)+r/2) := by
    have hp := pulse_secant hl hu (by linarith only [he,hyz])
    rw [he] at hp
    constructor <;> linarith only [hm,hp.1,hp.2,(abs_le.mp hf).1,(abs_le.mp hf).2,hr,hyz]
  change |u 2 t y-u 2 t z - (pulse (y-t)-pulse (z-t))| ≤ _ at ha
  change |u 3 t (1-y)-u 3 t (1-z) - (pulse (1-y-t)-pulse (1-z-t))| ≤ _ at hb
  have hsym (q : ℝ) : pulse (1-q-t) = pulse (q+t) := by unfold pulse; ring
  rw [hsym,hsym] at hb
  exact ⟨est ha (by linarith only [hy]) (by linarith only [hz,h₁]) (by ring),
    est hb (by linarith only [hy,h₁]) (by linarith only [hz]) (by ring)⟩

theorem cone_iterate (hβ : β ∈ slab) (h : Experiment d β u) (n : ℕ) :
    WaterCone u (3*(1/2)^n) := by
  induction n with
  | zero =>
    intro t ht y z hy hz hyz
    have ht' : t ∈ slab := ⟨ht.1,by linarith only [ht.2]⟩
    have hu := solution_bound (mix_range d) hβ (packet_fits _) h
    have hp (i : Idx) (q w : ℝ) (hq : q ∈ slab) (hw : w ∈ slab) :
        u i t q-u i t w ∈ Icc ((z-y)/32-3*(1/2)^0) (5*(z-y)+3*(1/2)^0) := by
      have hh := abs_le.mp ((abs_sub _ _).trans (add_le_add (hu i _ ht' _ hq) (hu i _ ht' _ hw)))
      norm_num
      constructor <;> linarith only [hh.1,hh.2,hyz,hy,hz,ht.1]
    constructor <;> apply hp <;> constructor <;> linarith only [hy,hz,hyz,ht.1]
  | succ n ih =>
    rw [pow_succ,show 3*((1/2:ℝ)^n*(1/2))=3*(1/2:ℝ)^n/2 by ring]
    exact cone_step hβ h (by positivity) ih

theorem water_slope (hβ : β ∈ slab) (h : Experiment d β u)
    {y z : ℝ} (hy : 0.87 ≤ y) (hz : z ≤ 0.925) (hyz : y ≤ z) :
    (z-y)/32 ≤ waterV u (1/16) y - waterV u (1/16) z := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have hl := (tendsto_const_nhds (x := (z-y)/32)).sub (hp.const_mul 3)
  rw [mul_zero,sub_zero] at hl
  refine le_of_tendsto' hl (fun n => ?_)
  obtain ⟨ha,hb⟩ := cone_iterate hβ h n (1/16) (by norm_num) y z
    (by linarith only [hy]) (by linarith only [hz]) hyz
  dsimp only [waterV,speed]
  linarith only [ha.1,hb.1]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.pulse_secant
#print axioms Kasumi.Bath.parallel_paths
#print axioms Kasumi.Bath.water_drives
#print axioms Kasumi.Bath.cone_step
#print axioms Kasumi.Bath.cone_iterate
#print axioms Kasumi.Bath.water_slope
