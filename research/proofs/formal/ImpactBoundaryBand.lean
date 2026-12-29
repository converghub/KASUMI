import ImpactBoundaryEndpoint
import ImpactHybridBounds

/-! Cost of the two mixed cells under axial momentum averaging.
Only the independent check by division by the cell mass requires
strictly positive band width. The continuum law allows zero padding. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Film Set

def band (a b u H f : ℝ) :=
  let m := a * (H*f)
  let n := b * (H*(1-f))
  2 * m * n / (m+n) * u^2

def directBand (a b u H f : ℝ) :=
  let m := a * (H*f)
  let n := b * (H*(1-f))
  2 * (m * u^2 - (m*u)^2 / (m+n))

def bandCap (a b u H : ℝ) :=
  2 * H * a * b / (Real.sqrt a + Real.sqrt b)^2 * u^2

theorem band_check {a b H f : ℝ} (u : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < H) (hf : f ∈ Icc (0:ℝ) 1) :
    directBand a b u H f = band a b u H f := by
  obtain ⟨hl,hr,he⟩ := Hybrid.part hh.le hf
  have hp : 0 < a * (H*f) + b * (H*(1-f)) :=
    Coarse.cutMass_pos ⟨a,b,u,0,ha,hb⟩ hl hr (he.symm ▸ hh)
  simp only [directBand,band]
  field_simp
  ring

theorem band_loss (D : Coarse.Front) (H f : ℝ) :
    Hybrid.loss D H f = band D.a D.b (D.u-D.v) H f := by
  simp only [Hybrid.loss,Coarse.jumpCost,Coarse.cutMass,band]
  ring

theorem band_cap (D : Coarse.Front) (H : ℝ) :
    Hybrid.cap D H = bandCap D.a D.b (D.u-D.v) H := by
  simp only [Hybrid.cap,Coarse.peak,Coarse.rootSum,bandCap]
  ring

variable (d : Setup) {S : Stack} (w : Window S) {A B f g : ℝ}

def entryWidth (M : ℕ) :=
  min (S.gas.s * w.start - w.left) (-S.gas.s * w.start) / M

def exitWidth (M : ℕ) :=
  min ((S.solid.c-S.speed) * tailTime w) (w.right-S.depth-S.solid.c * tailTime w) / M

def entryBand (S : Stack) (A f : ℝ) :=
  band S.gas.post.ρ S.gas.a.ρ S.gas.v A f

def exitBand (S : Stack) (B g : ℝ) :=
  band (S.solid.ρ / Solid.stretchRatio S.solid S.speed) S.solid.ρ S.speed B g

def spaceError (S : Stack) (A B f g : ℝ) := exitBand S B g - entryBand S A f

theorem entry_width (M : ℕ) : entryWidth w M = Hybrid.initialSpace w / M := by
  rw [entryWidth,Hybrid.initialSpace,Hybrid.frontStart,zero_sub,neg_mul]

theorem exit_width (M : ℕ) : exitWidth w M = Hybrid.finalSpace w / M := by
  rw [exitWidth,Hybrid.finalSpace,Hybrid.frontEnd,Hybrid.baseEnd,Coarse.solidTip,Coarse.solidEdge,
    tailTime,sub_mul,add_sub_add_left_eq_sub,sub_add_eq_sub_sub]

theorem widths (h : S.Oriented) {M : ℕ} (hm : 0 < M) :
    entryWidth w M ∈ Icc 0 (Hybrid.initialSpace w) ∧
    exitWidth w M ∈ Icc 0 (Hybrid.finalSpace w) := by
  rw [entry_width,exit_width]
  exact ⟨Hybrid.refined (Hybrid.start_room w) hm,Hybrid.refined (Hybrid.end_room w h) hm⟩

theorem widths_positive (h : S.Oriented) {M : ℕ} (hm : 0 < M) :
    (0 < entryWidth w M ↔ w.left < S.gas.s * w.start) ∧
    (0 < exitWidth w M ↔ S.depth + S.solid.c * tailTime w < w.right) := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have hg := mul_neg_of_pos_of_neg S.gas.speed_pos w.early
  have ht := mul_pos (sub_pos.mpr (show S.speed < S.solid.c from h)) (sub_pos.mpr w.late)
  simp only [entryWidth,exitWidth,lt_div_iff₀ hp,zero_mul,lt_min_iff,neg_mul,
    neg_pos.mpr hg,and_true,sub_pos,tailTime,ht,true_and]
  rw [lt_sub_iff_add_lt']

/-- Parametrization by lead time, fraction of the return delay and
equal padding on the two sides, as in the numerical window builder. -/
def solverWindow (S : Stack) {lead η pad : ℝ} (hl : 0 < lead) (he : η ∈ Ioc (0:ℝ) 1)
    (hp : 0 < pad) : Window S :=
  enclosure S (neg_neg_of_pos hl)
    (lt_add_of_pos_right S.arrive (mul_pos he.1 (sub_pos.mpr S.delay)))
    (Or.inl (by linarith only [mul_le_of_le_one_left (sub_pos.mpr S.delay).le he.2]))
    pad hp.le

theorem padded_widths (S : Stack) (h : S.Oriented) {lead η pad : ℝ}
    (hl : 0 < lead) (he : η ∈ Ioc (0:ℝ) 1) (hp : 0 < pad) {M : ℕ} (hm : 0 < M) :
    let v := solverWindow S hl he hp
    tailTime v = η * ((S.depth-S.water.v*S.arrive)/(S.water.v-S.water.rear S.load)) ∧
    0 < entryWidth v M ∧ 0 < exitWidth v M := by
  intro v
  obtain ⟨ha,hb⟩ := widths_positive v h hm
  rw [ha,hb]
  refine ⟨?_,?_,lt_add_of_pos_right _ hp⟩
  · simp only [tailTime,v,solverWindow,enclosure,Stack.back,add_sub_cancel_left]
  exact (sub_lt_self _ hp).trans_le (min_le_left _ _)

theorem plate_density (S : Stack) :
    S.solid.ρ / Solid.stretchRatio S.solid 0 = S.solid.ρ := by
  simp [Solid.stretchRatio]

theorem losses (h : S.Oriented) (ha : A ∈ Icc 0 (Hybrid.initialSpace w))
    (hb : B ∈ Icc 0 (Hybrid.finalSpace w)) (hf : f ∈ Icc (0:ℝ) 1)
    (hg : g ∈ Icc (0:ℝ) 1) :
    Hybrid.initialLoss d w A f = entryBand S A f ∧
    Hybrid.finalLoss d w B g = exitBand S B g := by
  simp only [Hybrid.initial_loss d w h ha hf,Hybrid.final_loss d w h hb hg,band_loss,
    Coarse.compressionFront,Coarse.plateFront,plate_density,sub_zero,entryBand,exitBand,and_self]

theorem spatial_error (h : S.Oriented) (ha : A ∈ Icc 0 (Hybrid.initialSpace w))
    (hb : B ∈ Icc 0 (Hybrid.finalSpace w)) (hf : f ∈ Icc (0:ℝ) 1)
    (hg : g ∈ Icc (0:ℝ) 1) :
    Hybrid.spatial d w A B f g = spaceError S A B f g := by
  obtain ⟨hl,hr⟩ := losses d w h ha hb hf hg
  rw [Hybrid.spatial,hl,hr,spaceError]

theorem cap_values (S : Stack) (h : S.Oriented) (A B : ℝ) :
    Hybrid.entryCap (S := S) A = bandCap S.gas.post.ρ S.gas.a.ρ S.gas.v A ∧
    Hybrid.exitCap h B =
      bandCap (S.solid.ρ / Solid.stretchRatio S.solid S.speed) S.solid.ρ S.speed B := by
  simp only [Hybrid.entryCap,Hybrid.exitCap,band_cap,Coarse.compressionFront,Coarse.plateFront,
    plate_density,sub_zero,and_self]

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.band_check
#print axioms Kasumi.Impact.Boundary.band_loss
#print axioms Kasumi.Impact.Boundary.band_cap
#print axioms Kasumi.Impact.Boundary.entry_width
#print axioms Kasumi.Impact.Boundary.exit_width
#print axioms Kasumi.Impact.Boundary.widths
#print axioms Kasumi.Impact.Boundary.widths_positive
#print axioms Kasumi.Impact.Boundary.padded_widths
#print axioms Kasumi.Impact.Boundary.plate_density
#print axioms Kasumi.Impact.Boundary.losses
#print axioms Kasumi.Impact.Boundary.spatial_error
#print axioms Kasumi.Impact.Boundary.cap_values
