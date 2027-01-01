import bath_data
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


def Controlled (v : Flow) (c : ℝ) : Prop := ∀ i, ∀ t ∈ slab, ∀ x ∈ slab, |v i t x| ≤ c
def Near (v w : Flow) (c : ℝ) : Prop := ∀ i, ∀ t ∈ slab, ∀ x ∈ slab, |v i t x-w i t x| ≤ c

structure Initial (b : ℝ) (g : Profile) : Prop where
  cont : ∀ i, Continuous (g i)
  fits : ∀ i, g i 0 = scatter b (fun j => g j 1) i
  size : ∀ i, ∀ x ∈ slab, |g i x| ≤ 7/8

def lineInt (F : Field) (y l r : ℝ) := ∫ z in l..r, F z (y+z)
def direct (g : Profile) (F : Flow) (i : Idx) (t x : ℝ) :=
  g i (x-t) + lineInt (F i) (x-t) 0 t
def out (g : Profile) (F : Flow) (t : ℝ) : Values := fun i => direct g F i t 1
def run (b : ℝ) (g : Profile) (F : Flow) (i : Idx) (t x : ℝ) :=
  if t ≤ x then direct g F i t x
  else scatter b (out g F (t-x)) i + lineInt (F i) (x-t) (t-x) t

variable {b : ℝ} {g : Profile} {F H : Flow}

theorem scatter_near (hb : b ∈ slab) {v w : Values} {d : ℝ}
    (h : ∀ i, |v i-w i| ≤ d) (i : Idx) :
    |scatter b v i-scatter b w i| ≤ d := by
  have ha {c : ℝ} (hc : c ∈ slab) (i j : Idx) :
      |turn c (v i) (v j) - turn c (w i) (w j)| ≤ d := by
    unfold turn
    rw [add_sub_add_comm,← mul_sub,← mul_sub]
    have hn : 0 ≤ 1-c := sub_nonneg.mpr hc.2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hn,abs_of_nonneg hc.1]
    linarith only [mul_le_mul_of_nonneg_left (h i) hn,mul_le_mul_of_nonneg_left (h j) hc.1]
  have hk : (1/2:ℝ) ∈ slab := by norm_num [slab]
  fin_cases i
  · exact h 1
  · exact ha hk 0 3
  · exact ha hk 3 0
  · exact ha hb 2 5
  · exact ha hb 5 2
  · exact h 4

theorem scatter_size (hb : b ∈ slab) {v : Values} {d : ℝ}
    (h : ∀ i, |v i| ≤ d) (i : Idx) : |scatter b v i| ≤ d := by
  have ha : scatter b (fun _ => 0) i = 0 := by
    fin_cases i <;> simp [scatter,turn]
  simpa only [ha,sub_zero] using scatter_near hb (w := fun _ => 0) (v := v)
    (d := d) (by simpa only [sub_zero]) i

theorem scatter_cont {A : Type} [TopologicalSpace A] {v : A → Values}
    (h : ∀ i, Continuous (fun a => v a i)) (b : ℝ) (i : Idx) :
    Continuous (fun a => scatter b (v a) i) := by
  have ht (c : ℝ) (i j : Idx) : Continuous (fun x => turn c (v x i) (v x j)) :=
    (continuous_const.mul (h i)).add (continuous_const.mul (h j))
  fin_cases i
  · exact h 1
  · exact ht _ 0 3
  · exact ht _ 3 0
  · exact ht _ 2 5
  · exact ht _ 5 2
  · exact h 4

theorem line_cont {A : Type} [TopologicalSpace A] [FirstCountableTopology A]
    {y l r : A → ℝ} {f : Field} (hf : Cts f)
    (hy : Continuous y) (hl : Continuous l) (hr : Continuous r) :
    Continuous (fun a => lineInt f (y a) (l a) (r a)) := by
  have h : Continuous (Function.uncurry (fun a t => f t (y a+t))) :=
    Continuous.comp hf (continuous_snd.prodMk ((hy.comp continuous_fst).add continuous_snd))
  have he (a : A) : lineInt f (y a) (l a) (r a) =
      (∫ t in (0:ℝ)..r a, f t (y a+t)) - ∫ t in (0:ℝ)..l a, f t (y a+t) := by
    have hc : Continuous (fun t => f t (y a+t)) :=
      Continuous.comp hf (continuous_id.prodMk (continuous_const.add continuous_id))
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _))))
  simp_rw [he]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h hr).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h hl)

theorem run_cont (hg : Initial b g) (hF : ∀ i, Cts (F i)) (i : Idx) :
    Cts (run b g F i) := by
  have hd (i : Idx) : Cts (direct g F i) :=
    ((hg.cont i).comp (continuous_snd.sub continuous_fst)).add
      (line_cont (hF i) (continuous_snd.sub continuous_fst) continuous_const continuous_fst)
  have hu : ∀ j, Continuous (fun a : ℝ × ℝ => out g F (a.1-a.2) j) := fun j =>
    Continuous.comp (hd j) ((continuous_fst.sub continuous_snd).prodMk continuous_const)
  apply Continuous.if_le (hd i) ((scatter_cont (v := fun a : ℝ × ℝ => out g F (a.1-a.2)) hu b i).add
    (line_cont (hF i) (continuous_snd.sub continuous_fst)
      (continuous_fst.sub continuous_snd) continuous_fst)) continuous_fst continuous_snd
  intro a ha
  dsimp only [Function.uncurry,direct] at *
  have hz : out g F 0 = fun j => g j 1 := by funext j; simp [out,direct,lineInt]
  simp only [ha,sub_self,hz,hg.fits]

theorem run_boundary (hg : Initial b g) (F : Flow) {t : ℝ} (ht : t ∈ slab) (i : Idx) :
    run b g F i t 0 = scatter b (trace (run b g F) t) i := by
  have h : trace (run b g F) t = out g F t := by
    funext j
    exact if_pos ht.2
  rw [h,run]
  split
  · next hh =>
    have he : t = 0 := le_antisymm hh ht.1
    subst t
    have hz : out g F 0 = fun j => g j 1 := by funext j; simp [out,direct,lineInt]
    simp [hz,direct,lineInt,hg.fits]
  · simp [lineInt]

theorem run_along (b : ℝ) (g : Profile) (hF : ∀ i, Cts (F i)) (i : Idx) :
    Along (run b g F i) (F i) := by
  intro t _ x _ r _ _ _
  have hc : Continuous (fun s => F i s (x-t+s)) :=
    Continuous.comp (hF i) (continuous_id.prodMk (continuous_const.add continuous_id))
  have he (l : ℝ) : lineInt (F i) (x-t) l (t+r) - lineInt (F i) (x-t) l t =
      ∫ z in (0:ℝ)..r, F i (t+z) (x+z) := by
    unfold lineInt
    have hs : (∫ z in (0:ℝ)..r, F i (t+z) (x+z)) = ∫ z in t..t+r, F i z (x-t+z) := by
      have hh := intervalIntegral.integral_comp_add_left (fun z => F i z (x-t+z)) t (a := 0) (b := r)
      simp only [add_zero,sub_add_add_cancel] at hh
      convert hh using 1
      apply intervalIntegral.integral_congr
      intro z _
      dsimp only
      rw [show x-t+(t+z) = x+z by ring]
    rw [hs,sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  simp only [run,direct,add_le_add_iff_right,add_sub_add_right_eq_sub]
  split <;> simp only [add_sub_add_left_eq_sub,he]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.scatter_near
#print axioms Kasumi.Bath.scatter_size
#print axioms Kasumi.Bath.scatter_cont
#print axioms Kasumi.Bath.line_cont
#print axioms Kasumi.Bath.run_cont
#print axioms Kasumi.Bath.run_boundary
#print axioms Kasumi.Bath.run_along
