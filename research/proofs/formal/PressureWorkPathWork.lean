import PressureWorkReused

/-! At fixed conductance, prediction and saved fields the work error is concave along affine storage changes. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable (k : Mesh V E) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
  (hs : SameLayout g k) {u v : Vec E} {x y q : Vec V}
  (hx : Solves g u x) (hy : Solves k v y)
  (hq : Solves (interpolate g k hb) (convex b u v) q)

def offset (u : Vec E) (p : Vec V) (f : Vec E) :=
  signed g u p f+sqN (R g) (defect g u p f)/2
def error (u : Vec E) (p : Vec V) (f : Vec E) (x : Vec V) :=
  stored g u p f-value g u x

variable (hw : g.w=k.w)

include hx in
theorem offset_formula (p : Vec V) (f : Vec E) :
    error g u p f x = offset g u p f-energy g (p-x)/2 := by
  rw [error,work_identity g u p f hx,gap,energy_swap,offset]

include hs hw
omit [Fintype V] in
theorem fixed_offset (u : Vec E) (p : Vec V) (f : Vec E) :
    offset g u p f=offset k u p f := by
  have he : R g=R k := by funext; rw [R,R,hw]
  rw [offset,offset,signed,signed,defect,defect,he,same_J g k hs hw]

omit hs in
omit [Fintype V] [Fintype E] in
theorem fixed_weight : (interpolate g k hb).w=g.w := by
  change convex b g.w k.w=g.w
  rw [convex,←hw]
  module

omit [Fintype V] in
omit hs in
theorem path_offset (u : Vec E) (p : Vec V) (f : Vec E) :
    offset (interpolate g k hb) u p f=offset g u p f :=
  fixed_offset (interpolate g k hb) g ⟨rfl,rfl⟩ (fixed_weight g k hb hw) u p f

variable (hy' : Solves k u y) (ht : Solves (interpolate g k hb) u q)
include hx hy' ht

theorem work_chord (p : Vec V) (f : Vec E) :
    error (interpolate g k hb) u p f q =
      (1-b)*error g u p f x+b*error k u p f y+
      ((1-b)*energy g (q-x)+b*energy k (q-y))/2 := by
  have he : convex b u u=u := by rw [convex]; module
  have ht' : Solves (interpolate g k hb) (convex b u u) q := by rw [he]; exact ht
  rw [offset_formula _ ht,offset_formula _ hx,offset_formula _ hy',
    path_offset g k hb hw,←fixed_offset g k hs hw]
  linarith only [path_law g k hb hs hx hy' ht' p]

theorem work_floor (p : Vec V) (f : Vec E) :
    min (error g u p f x) (error k u p f y) ≤ error (interpolate g k hb) u p f q := by
  rw [work_chord g k hb hs hx hw hy' ht]
  have h₀ := sub_nonneg.mpr hb.2
  apply le_add_of_le_of_nonneg _ (div_nonneg
    (add_nonneg (mul_nonneg h₀ (energy_nn ..)) (mul_nonneg hb.1 (energy_nn ..))) zero_le_two)
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (error g u p f x)
    (error k u p f y)) h₀
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (error g u p f x)
    (error k u p f y)) hb.1
  linarith only [h₁,h₂]

omit hx hy' in
theorem work_cut (p z : Vec V) (f : Vec E) :
    error (interpolate g k hb) u p f q ≤ offset g u p f-
      ((1-b)*variation g u p (z-p)+b*variation k u p (z-p))/2 := by
  have he : convex b u u=u := by rw [convex]; module
  rw [offset_formula _ ht,path_offset g k hb hw,
    ←path_variation g k hb hs u u,he,energy_swap]
  exact sub_le_sub le_rfl
    (div_le_div_of_nonneg_right (lower_pressure _ _ _ ht _) zero_le_two)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.offset_formula
#print axioms Kasumi.PressureWork.fixed_offset
#print axioms Kasumi.PressureWork.fixed_weight
#print axioms Kasumi.PressureWork.path_offset
#print axioms Kasumi.PressureWork.work_chord
#print axioms Kasumi.PressureWork.work_floor
#print axioms Kasumi.PressureWork.work_cut
