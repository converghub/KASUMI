import ImpactCoarseLedger

/-! Three actual fronts. Each cell may be any submeasure of the relevant
material slab. The transverse motion of the incident gas is transported,
and the liquid and solid retain their own shear and decay rates. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory

def compressionFront (I : Incident) : Front :=
  ⟨I.post.ρ,I.a.ρ,I.v,0,I.post.density,I.a.density⟩

def plateFront (S : Stack) (h : S.Oriented) : Front :=
  ⟨S.solid.ρ / Solid.stretchRatio S.solid S.speed,
    S.solid.ρ / Solid.stretchRatio S.solid 0, S.speed,0,
    div_pos S.solid.density (Solid.ratio_pos _ h),
    div_pos S.solid.density (Solid.ratio_pos _ S.solid.speed)⟩

def transported (I : Incident) (t x : ℝ) :=
  if x ≤ I.s * t then I.a.r I.d * (x - I.v * t) else x

def liquidOffset (d : Setup) (b i : Bool) (t : ℝ) :=
  d.α * (if b then 0 else (-1 : ℝ)) + sign b * d.V + sign i * drift d t

def solidOffset (d : Setup) (b : Bool) := d.rate * (if b then 0 else (-1 : ℝ))

structure LayerCell (f : Frame) (μ : Measure Vec) (D : Front) (x : ℝ)
    (v : Vec → ℝ) : Prop where
  moments : Moments f μ
  cut : Cut f μ 0 D (Plane x)
  middle : ∀ᵐ p ∂μ, f.v 1 p = 0
  transverse : ∀ᵐ p ∂μ, f.v 2 p = v p

theorem layer_exact {f : Frame} {μ : Measure Vec} {D : Front} {x : ℝ} {v : Vec → ℝ}
    (h : LayerCell f μ D x v) :
    resolved f μ - thermalCell f μ =
      jumpCost D (μ.real (Plane x)) (μ.real (Plane x)ᶜ) +
      (∫ p, f.ρ p * (v p - mean f μ 2)^2 / 2 ∂μ) := by
  rw [axial_cut h.moments h.cut h.middle]
  congr 1
  apply integral_congr_ae
  filter_upwards [h.transverse] with p hp
  exact congrArg (fun z => f.ρ p * (z - mean f μ 2)^2 / 2) hp

theorem layer_mono {f : Frame} {μ ν : Measure Vec} {D : Front} {x : ℝ} {v : Vec → ℝ}
    (h : LayerCell f μ D x v) (e : ν ≤ μ) : LayerCell f ν D x v :=
  ⟨moments_mono h.moments e,cut_mono h.cut e,ae_mono e h.middle,ae_mono e h.transverse⟩

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {t : ℝ}

theorem gas_point (ht : t ≤ 0) (p : Vec) (hx : p 0 ≤ 0) :
    Solution.field d w b i (embed t p) =
      if p 0 ≤ S.gas.s * t then S.incident else S.air := by
  rw [row_field,row,if_pos (ht.trans S.time_pos.le),if_pos ht]
  simp only [waiting,sheet,initialGas,Row.atPoint,Row.east,still_pos,path_pos,
    show embed t p 0 = t from rfl,show embed t p 1 = p 0 from rfl,
    sub_zero,zero_add,if_pos hx]

theorem gas_layer (h : S.Oriented) (ht : t ∈ Set.Icc w.start 0) :
    LayerCell (stateAt d w b i t) (slab w.left 0) (compressionFront S.gas) (S.gas.s*t)
      (fun p => S.f (transported S.gas t (p 0))) := by
  have hq := actual_moments d w b i h ⟨ht.1,ht.2.trans (S.time_pos.trans w.late).le⟩
  refine ⟨moments_mono hq (slab_mono le_rfl (S.deep.trans w.right_gt).le),
    ⟨measurable_plane _,?_⟩,?_,?_⟩
  all_goals
    filter_upwards [slab_ae w.left 0] with p hp
    simp only [stateAt,snapshot,gas_point d w b i ht.2 p hp.2.1,transported,
      Plane,Set.mem_setOf_eq]
    split
  · rename_i he
    exact ⟨fun _ => ⟨rfl,rfl⟩,fun hn => False.elim (hn he)⟩
  · rename_i he
    exact ⟨fun hn => False.elim (he hn),fun _ => ⟨rfl,rfl⟩⟩
  · rfl
  · rfl
  · change S.f (_ * (1 * (p 0 - 0 - _ * (t-0)))) = _
    rw [one_mul,sub_zero,sub_zero]
  change S.f (1 * (p 0 - 0 - 0 * (t-0))) = _
  simp only [one_mul,sub_zero,zero_mul]

theorem liquid_point (ht : 0 < t) (he : t ≤ S.arrive) (p : Vec)
    (hl : S.water.v * t < p 0) (hr : p 0 ≤ S.depth) :
    Solution.field d w b i (embed t p) =
      if p 0 ≤ S.water.s * t then wet d S.water.post S.water.v b i else wet d S.liquid 0 b i := by
  rw [row_field,row,if_pos he,if_neg (not_le.mpr ht)]
  simp only [crossing,sheet,travel,Row.atPoint,Row.east,still_pos,w.gas_ends.2.1,path_pos,
    show embed t p 0 = t from rfl,show embed t p 1 = p 0 from rfl,
    sub_zero,zero_add,if_pos hr,if_neg (not_le.mpr hl)]

theorem liquid_layer (h : S.Oriented) (ht : 0 < t) (he : t ≤ S.arrive) :
    LayerCell (stateAt d w b i t) (slab (S.water.v*t) S.depth)
      (compressionFront S.water) (S.water.s*t)
      (fun p => d.α * p 1 + liquidOffset d b i t) := by
  have hq := actual_moments d w b i h ⟨(w.early.trans ht).le,he.trans w.late.le⟩
  have hl := w.left_neg.le.trans (mul_pos S.water.pos ht).le
  refine ⟨moments_mono hq (slab_mono hl w.right_gt.le),⟨measurable_plane _,?_⟩,?_,?_⟩
  all_goals
    filter_upwards [slab_ae (S.water.v*t) S.depth] with p hp
    simp only [stateAt,snapshot,liquid_point d w b i ht he p hp.1 hp.2.1,Plane,Set.mem_setOf_eq]
    split
  · rename_i hx
    exact ⟨fun _ => ⟨rfl,rfl⟩,fun hn => False.elim (hn hx)⟩
  · rename_i hx
    exact ⟨fun hn => False.elim (hx hn),fun _ => ⟨rfl,rfl⟩⟩
  · rfl
  · rfl
  all_goals
    change lateral d b i (embed t p) = _
    cases b <;> simp [lateral,y,embed,liquidOffset] <;> ring

def solidEdge (S : Stack) (t : ℝ) := S.depth + S.speed * (t-S.arrive)
def solidTip (S : Stack) (t : ℝ) := S.depth + S.solid.c * (t-S.arrive)

theorem plate_point (ht : S.arrive < t) (p : Vec) (hl : solidEdge S t < p 0) :
    Solution.field d w b i (embed t p) =
      if p 0 ≤ solidTip S t then plate d S.solid S.speed b else plate d S.solid 0 b := by
  rw [row_field,row,if_neg (not_le.mpr ht),terminalRow]
  have hr : pos (aligned S) t < p 0 := by rw [aligned,path_pos]; exact hl
  split
  · rename_i hn
    have hf : pos (Release.forward S) t < p 0 := by
      have hh := (S.water.rear_order S.load).2.le
      rw [Release.forward,path_pos]
      exact (add_le_add_left (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ht.le)) _).trans_lt hl
    simp only [Release.after,Release.cell,Release.downstream,sheet,Row.atPoint,Row.east,
      show embed t p 0 = t from rfl,show embed t p 1 = p 0 from rfl,if_neg (not_le.mpr hf),
      if_neg (not_le.mpr hr),moving,path_pos,solidTip]
  simp only [coupled,sheet,Row.atPoint,Row.east,(return_ends d S b i).2.1,
    show embed t p 0 = t from rfl,show embed t p 1 = p 0 from rfl,
    if_neg (not_le.mpr hr),moving,path_pos,solidTip]

theorem plate_layer (h : S.Oriented) (ht : S.arrive < t) (he : t ≤ w.finish) :
    LayerCell (stateAt d w b i t) (slab (solidEdge S t) w.right)
      (plateFront S h) (solidTip S t) (fun p => d.rate * p 1 + solidOffset d b) := by
  have hq := actual_moments d w b i h ⟨(w.early.trans (S.time_pos.trans ht)).le,he⟩
  have hl := w.left_neg.le.trans (add_pos S.deep (mul_pos S.speed_pos (sub_pos.mpr ht))).le
  refine ⟨moments_mono hq (slab_mono hl le_rfl),⟨measurable_plane _,?_⟩,?_,?_⟩
  all_goals
    filter_upwards [slab_ae (solidEdge S t) w.right] with p hp
    simp only [stateAt,snapshot,plate_point d w b i ht p hp.1,Plane,Set.mem_setOf_eq]
    split
  · rename_i hx
    exact ⟨fun _ => ⟨rfl,rfl⟩,fun hn => False.elim (hn hx)⟩
  · rename_i hx
    exact ⟨fun hn => False.elim (hx hn),fun _ => ⟨rfl,rfl⟩⟩
  · rfl
  · rfl
  all_goals
    change d.rate * y b (embed t p) = _
    simp [y,embed,solidOffset,mul_add]

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.layer_exact
#print axioms Kasumi.Impact.Coarse.layer_mono
#print axioms Kasumi.Impact.Coarse.gas_point
#print axioms Kasumi.Impact.Coarse.gas_layer
#print axioms Kasumi.Impact.Coarse.liquid_point
#print axioms Kasumi.Impact.Coarse.liquid_layer
#print axioms Kasumi.Impact.Coarse.plate_point
#print axioms Kasumi.Impact.Coarse.plate_layer
