import CoupledBulk
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! A graph chart moves a spatial coordinate by h(t,x). The normal
derivative of h may vary. Both bounding graphs can move independently. -/
noncomputable section
namespace Kasumi.Coupled.Chart
open Finset MeasureTheory

def warp (n : Slot) (h : Scalar) (x : X) : X := x + h x • basis n
def weight (n : Slot) (h : Scalar) (x : X) := 1 + dx n h x
def correction (n : Slot) (h : Scalar) (C : Current) (x : X) :=
  ∑ j, dx j h x * C j (warp n h x)
def pull (n : Slot) (h : Scalar) (C : Current) : Current :=
  fun k x => weight n h x * C k (warp n h x) - basis n k * correction n h C x

variable {h : Scalar} {C : Current} {z : X} {n : Slot}

theorem dd (hh : ContDiffAt ℝ 2 h z) :
    DifferentiableAt ℝ (fderiv ℝ h) z :=
  (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl

theorem diff_dx (hh : ContDiffAt ℝ 2 h z) (k : Slot) :
    DifferentiableAt ℝ (dx k h) z :=
  ((dd hh).hasFDerivAt.clm_apply (hasFDerivAt_const (basis k) z)).differentiableAt

theorem mixed (hh : ContDiffAt ℝ 2 h z) (k j : Slot) :
    dx k (dx j h) z = dx j (dx k h) z := by
  have a (u v : Slot) : dx u (dx v h) z =
      fderiv ℝ (fderiv ℝ h) z (basis u) (basis v) := by
    unfold dx
    rw [((dd hh).hasFDerivAt.clm_apply (hasFDerivAt_const (basis v) z)).fderiv]
    simp
  rw [a,a]
  exact hh.isSymmSndFDerivAt (by simp) _ _

theorem shift_diff (hh : ContDiffAt ℝ 2 h z) (j : Slot) :
    DifferentiableAt ℝ (warp j h) z :=
  ((hasFDerivAt_id z).add ((hh.differentiableAt (by norm_num)).hasFDerivAt.smul_const
    (basis j))).differentiableAt

theorem chain (hh : ContDiffAt ℝ 2 h z) {f : Scalar}
    (hf : DifferentiableAt ℝ f (warp n h z)) (k : Slot) :
    dx k (fun x => f (warp n h x)) z =
      dx k f (warp n h z) + dx k h z * dx n f (warp n h z) := by
  have a := (hasFDerivAt_id z).add
    ((hh.differentiableAt (by norm_num)).hasFDerivAt.smul_const (basis n))
  change dx k (f ∘ warp n h) z = _
  unfold dx
  rw [(hf.hasFDerivAt.comp z a).fderiv]
  simp [warp]

theorem product {f g : Scalar} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (k : Slot) :
    dx k (fun x => f x * g x) z = f z * dx k g z + g z * dx k f z := by
  unfold dx
  rw [fderiv_mul hf hg]
  simp

theorem weight_diff (hh : ContDiffAt ℝ 2 h z) (i : Slot) :
    DifferentiableAt ℝ (weight i h) z :=
  (differentiableAt_const _).add (diff_dx hh i)

theorem weight_rate (hh : ContDiffAt ℝ 2 h z) (k j : Slot) :
    dx k (weight j h) z = dx j (dx k h) z := by
  rw [←mixed hh k j]
  unfold dx weight
  rw [fderiv_add (differentiableAt_const _) (diff_dx hh j)]
  simp [dx]
  rfl

theorem corr_diff (hh : ContDiffAt ℝ 2 h z)
    (hc : ∀ k, DifferentiableAt ℝ (C k) (warp n h z)) :
    DifferentiableAt ℝ (correction n h C) z :=
  DifferentiableAt.sum fun i _ =>
    (diff_dx hh i).mul ((hc i).comp z (shift_diff hh n))

theorem pulled_diff (hh : ContDiffAt ℝ 2 h z)
    (hc : ∀ k, DifferentiableAt ℝ (C k) (warp n h z)) (k : Slot) :
    DifferentiableAt ℝ (pull n h C k) z :=
  ((weight_diff hh n).mul ((hc k).comp z (shift_diff hh n))).sub
    ((differentiableAt_const _).mul (corr_diff hh hc))

theorem pull_rate (hh : ContDiffAt ℝ 2 h z)
    (hc : ∀ k, DifferentiableAt ℝ (C k) (warp n h z)) (k : Slot) :
    dx k (pull n h C k) z =
      dx k (fun x => weight n h x * C k (warp n h x)) z -
        basis n k * dx k (correction n h C) z := by
  have a : DifferentiableAt ℝ (fun x => C k (warp n h x)) z :=
    (hc k).comp z (shift_diff hh n)
  have b : DifferentiableAt ℝ (fun x : X => basis n k) z := differentiableAt_const _
  unfold pull dx
  rw [fderiv_sub ((weight_diff hh n).mul a) (b.mul (corr_diff hh hc)),
    fderiv_mul b (corr_diff hh hc)]
  simp

theorem piola (hh : ContDiffAt ℝ 2 h z)
    (hc : ∀ k, DifferentiableAt ℝ (C k) (warp n h z)) :
    divergence (pull n h C) z = weight n h z * divergence C (warp n h z) := by
  have e : (∑ k, basis n k * dx k (correction n h C) z) =
      dx n (correction n h C) z := by
    rw [sum_eq_single n]
    · simp [basis]
    · exact fun i _ hi => by simp [basis,Pi.single_eq_of_ne hi]
    · simp
  have d (k : Slot) : DifferentiableAt ℝ (fun x => C k (warp n h x)) z :=
    (hc k).comp z (shift_diff hh n)
  have a : dx n (correction n h C) z =
      ∑ k, dx n (fun x => dx k h x * C k (warp n h x)) z :=
    dx_sum _ (fun k => (diff_dx hh k).mul (d k)) _
  simp only [divergence,pull_rate hh hc]
  rw [sum_sub_distrib,e,a,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [product (weight_diff hh n) (d k),product (diff_dx hh k) (d k),
    weight_rate hh,chain hh (hc k),chain hh (hc k)]
  unfold weight
  ring

/-- Spatially normal face with time still among its parameters. -/
def normal (n : Slot) (h : Scalar) (z : X) (j : Axis) :=
  weight n h z * basis n j.succ - dx j.succ h z

theorem face_rate (hn : n ≠ 0) (h : Scalar) (z : X) (C : Current) :
    pull n h C n z = (∑ j, normal n h z j * C j.succ (warp n h z)) -
      dx 0 h z * C 0 (warp n h z) := by
  have e : (∑ j : Axis, basis n j.succ * C j.succ (warp n h z)) =
      C n (warp n h z) := by
    have a : (∑ k, basis n k * C k (warp n h z)) = C n (warp n h z) := by
      rw [sum_eq_single n]
      · simp [basis]
      · exact fun i _ hi => by simp [basis,Pi.single_eq_of_ne hi]
      · simp
    rw [Fin.sum_univ_succ] at a
    simpa [basis,Pi.single_eq_of_ne (Ne.symm hn)] using a
  unfold pull correction normal
  rw [Fin.sum_univ_succ]
  simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,e]
  simp only [basis,Pi.single_eq_same]
  ring

structure Box where
  a : X
  b : X
  le : a ≤ b
  axis : Axis

def dir (B : Box) : Slot := B.axis.succ
def plane (B : Box) (k : Slot) : Measure Vec :=
  volume.restrict (Set.Icc (B.a ∘ k.succAbove) (B.b ∘ k.succAbove))
def cube (B : Box) : Measure X := volume.restrict (Set.Icc B.a B.b)
def edge (C : Current) (k : Slot) (t : X) (y : Vec) :=
  C k (k.insertNth (t k) y)
def flux (B : Box) (C : Current) (k : Slot) (t : X) :=
  ∫ y, edge C k t y ∂plane B k
def wall (B : Box) (C : Current) :=
  ∑ k ∈ (univ.erase (0 : Slot)).erase (dir B), (flux B C k B.b - flux B C k B.a)

variable {B : Box}

theorem gauss (B : Box) (C : Current)
    (hc : ∀ x ∈ Set.Icc B.a B.b, ∀ k, DifferentiableAt ℝ (C k) x)
    (hi : Integrable (divergence C) (cube B)) :
    (∫ x, divergence C x ∂cube B) = (flux B C 0 B.b - flux B C 0 B.a) +
      (flux B C (dir B) B.b - flux B C (dir B) B.a) + wall B C := by
  have e : (∫ x, divergence C x ∂cube B) = ∑ k, (flux B C k B.b - flux B C k B.a) := by
    refine integral_divergence_of_hasFDerivWithinAt_off_countable' B.a B.b B.le C
      (fun k => fderiv ℝ (C k)) ∅ Set.countable_empty
      (fun k x hx => (hc x hx k).continuousAt.continuousWithinAt) ?_ hi
    intro x hx k
    have a (i : Slot) := hx.1 i (Set.mem_univ _)
    exact (hc x ⟨fun i => (a i).1.le,fun i => (a i).2.le⟩ k).hasFDerivAt
  rw [e,←add_sum_erase _ _ (mem_univ (0 : Slot)),
    ←add_sum_erase _ _ (show dir B ∈ univ.erase (0 : Slot) from
      mem_erase.mpr ⟨Fin.succ_ne_zero _,mem_univ _⟩),←add_assoc]
  rfl

variable {I : Type*} [Fintype I]
structure Tile (I : Type*) where
  h : Scalar
  m : Mixture I

def physical (B : Box) (T : Tile I) := warp (dir B) T.h
def field (B : Box) (T : Tile I) := pull (dir B) T.h (current T.m)
def weighted (B : Box) (T : Tile I) (s : Scalar) (x : X) :=
  weight (dir B) T.h x * s (physical B T x)
def amount (B : Box) (T : Tile I) (s : Scalar) :=
  ∫ x, weighted B T s x ∂cube B

structure Solution (B : Box) (T : Tile I) : Prop where
  smooth : ∀ x ∈ Set.Icc B.a B.b, ContDiffAt ℝ 2 T.h x
  oriented : ∀ x ∈ Set.Icc B.a B.b, 0 < weight (dir B) T.h x
  system : ∀ x ∈ Set.Icc B.a B.b, System T.m (physical B T x)
  rev : Integrable (weighted B T (compression T.m)) (cube B)
  friction : Integrable (weighted B T (drag T.m)) (cube B)
  visc : ∀ a, Integrable (weighted B T (loss T.m a)) (cube B)

variable {T : Tile I}

theorem tile_rate (h : Solution B T) {x : X} (hx : x ∈ Set.Icc B.a B.b) :
    divergence (field B T) x = weighted B T (compression T.m) x +
      weighted B T (drag T.m) x + weighted B T (loss T.m false) x +
      weighted B T (loss T.m true) x := by
  have p := h.system x hx
  unfold field weighted
  rw [piola (h.smooth x hx) (current_diff p)]
  change weight _ _ _ * divergence _ (physical B T x) = _
  rw [(mixture_rate p).1]
  ring

theorem tile_balance (h : Solution B T) :
    (flux B (field B T) 0 B.b - flux B (field B T) 0 B.a) +
      (flux B (field B T) (dir B) B.b - flux B (field B T) (dir B) B.a) +
      wall B (field B T) = amount B T (compression T.m) + amount B T (drag T.m) +
        amount B T (loss T.m false) + amount B T (loss T.m true) ∧
    0 ≤ amount B T (drag T.m) ∧ 0 ≤ amount B T (loss T.m false) ∧
    0 ≤ amount B T (loss T.m true) := by
  have pos (s : Scalar) (hs : ∀ z, System T.m z → 0 ≤ s z) : 0 ≤ amount B T s :=
    setIntegral_nonneg measurableSet_Icc fun x hx => mul_nonneg
      (h.oriented x hx).le (hs _ (h.system x hx))
  refine ⟨?_,pos _ (fun _ p => (mixture_rate p).2.1),
    pos _ (fun _ p => (mixture_rate p).2.2.1),pos _ (fun _ p => (mixture_rate p).2.2.2)⟩
  have a := h.rev.add h.friction
  have c := a.add (h.visc false)
  have d : IntegrableOn (divergence (field B T)) (Set.Icc B.a B.b) volume :=
    IntegrableOn.congr_fun (c.add (h.visc true))
      (fun _ hx => (tile_rate h hx).symm) measurableSet_Icc
  rw [←gauss B (field B T)
    (fun x hx => pulled_diff (h.smooth x hx) (current_diff (h.system x hx))) d]
  have e := setIntegral_congr_fun (μ := (volume : Measure X)) (f := divergence (field B T))
    (g := fun x => weighted B T (compression T.m) x + weighted B T (drag T.m) x +
      weighted B T (loss T.m false) x + weighted B T (loss T.m true) x)
    (measurableSet_Icc (a := B.a) (b := B.b)) (fun _ hx => tile_rate h hx)
  exact e.trans (by
    change (∫ x, _ ∂cube B) = _
    erw [integral_add c (h.visc true), integral_add a (h.visc false),integral_add h.rev h.friction]
    rfl)

end Kasumi.Coupled.Chart
#print axioms Kasumi.Coupled.Chart.dd
#print axioms Kasumi.Coupled.Chart.diff_dx
#print axioms Kasumi.Coupled.Chart.mixed
#print axioms Kasumi.Coupled.Chart.shift_diff
#print axioms Kasumi.Coupled.Chart.chain
#print axioms Kasumi.Coupled.Chart.product
#print axioms Kasumi.Coupled.Chart.weight_diff
#print axioms Kasumi.Coupled.Chart.weight_rate
#print axioms Kasumi.Coupled.Chart.corr_diff
#print axioms Kasumi.Coupled.Chart.pulled_diff
#print axioms Kasumi.Coupled.Chart.pull_rate
#print axioms Kasumi.Coupled.Chart.piola
#print axioms Kasumi.Coupled.Chart.face_rate
#print axioms Kasumi.Coupled.Chart.gauss
#print axioms Kasumi.Coupled.Chart.tile_rate
#print axioms Kasumi.Coupled.Chart.tile_balance
