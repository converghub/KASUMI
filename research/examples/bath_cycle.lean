import bath_pressure
import bath_stroke
import bath_motion

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


/-- A unit generalized mass. The two faces have half a unit each.
The trial clipping is used only for the fixed point construction. -/
structure Cycle (b β : ℝ) (A : ℝ → ℝ) (g : Profile) (q : ℝ → ℝ) (u : Flow) : Prop where
  cont : Continuous q
  rays : Response b β (net A q) g u
  advance : ∀ t ∈ slab, q t = push (heatIn (net A q) g u) t

variable {q p A : ℝ → ℝ} {u v : Flow} {b β t e r : ℝ} {g : Profile}

theorem cycle_exists (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A) (hg : Initial b g) :
    ∃ q u, Cycle b β A g q u := by
  let w := (update_contracts hb hβ ha hg).fixedPoint
  have hw : update hb hβ ha hg w = w := (update_contracts hb hβ ha hg).fixedPoint_isFixedPt
  refine ⟨trial w,predict hb hβ ha hg w,trial_cont w,predict_solves hb hβ ha hg w,?_⟩
  intro t ht
  let T := heatIn (net A (trial w)) g (predict hb hβ ha hg w)
  have he : w (clipAt t) = push T t := by
    rw [show clipAt t = ⟨t,ht⟩ from Subtype.ext (unclip ht)]
    exact congrArg (fun z : History => z ⟨t,ht⟩) hw.symm
  rw [trial,he,unclip (push_range T ht)]

theorem cycle_range (h : Cycle b β A g q u) (ht : t ∈ slab) : q t ∈ slab := by
  rw [h.advance t ht]
  exact push_range _ ht

theorem stored_cont (hc : ∀ i, Box 0 1 1 (u i)) : ContinuousOn (storeE u) slab := by
  refine (energy_continuous (read_cont (readOn u hc))).continuousOn.congr ?_
  intro t ht
  unfold storeE
  apply Finset.sum_congr rfl
  intro i _
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  have he : readBlock (readOn u hc) i t x = u i t x :=
    read_at (readOn u hc) (⟨t,ht⟩,⟨x,hx⟩) i
  simp only [he]

theorem heat_cont (ha : Continuous A) (g : Profile) (hc : ∀ i, Box 0 1 1 (u i)) :
    ContinuousOn (heatIn A g u) slab :=
  (ha.continuousOn.add continuousOn_const).sub (stored_cont hc)

def recordSpeed (q : ℝ → ℝ) (h : Continuous q) : History :=
  ⟨fun t => q t, h.comp continuous_subtype_val⟩

theorem speed_metric (hq : Continuous q) (hp : Continuous p) (he : 0 ≤ e) :
    dist (recordSpeed q hq) (recordSpeed p hp) ≤ e ↔ ∀ t ∈ slab, |q t - p t| ≤ e := by
  rw [ContinuousMap.dist_le he]
  simp only [Real.dist_eq]
  exact ⟨fun h t ht => h ⟨t,ht⟩,fun h t => h t t.property⟩

/-- Simultaneous a posteriori estimate. The trial rays are within e of
the exact response to the trial speed. No computed trajectory of the
coupled system is needed on the right hand side. -/
theorem joint_bound (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A) (hg : Initial b g)
    (h : Cycle b β A g q u) (hp : Continuous p) (hs : ∀ t ∈ slab, p t ∈ slab)
    (hc : ∀ i, Box 0 1 1 (v i)) (hv : Controlled v 1)
    {z : Flow} (hz : Response b β (net A p) g z) (he : Near z v e)
    (hr : ∀ t ∈ slab, |p t - push (heatIn (net A p) g v) t| ≤ r) :
    (∀ t ∈ slab, |q t - p t| ≤ (32*r+24*e)/25) ∧ Near u v ((4*r+28*e)/25) := by
  let m := dist (recordSpeed q h.cont) (recordSpeed p hp)
  have hm : 0 ≤ m := dist_nonneg
  have hd := (speed_metric h.cont hp hm).mp le_rfl
  have hn (t : ℝ) (ht : t ∈ slab) : |net A q t-net A p t| ≤ m :=
    (net_diff A (cycle_range h ht) (hs t ht)).trans (hd t ht)
  have hf := (response_input hb hβ hg h.rays hz hn).1
  have hu : Near u v (m/8+e) := fun i t ht x hx =>
    (abs_sub_le _ (z i t x) _).trans (add_le_add (hf i t ht x hx) (he i t ht x hx))
  have hh (t : ℝ) (ht : t ∈ slab) :
      |heatIn (net A q) g u t - heatIn (net A p) g v t| ≤ m + 6*(m/8+e) := by
    rw [heatIn,heatIn,sub_sub_sub_comm,add_sub_add_right_eq_sub]
    exact (abs_sub _ _).trans (add_le_add (hn t ht)
      (energy_error h.rays.solves.cont hc (solution_bound hb hβ hg h.rays) hv hu ht))
  have ht₀ : (0:ℝ) ∈ slab := ⟨le_rfl,zero_le_one⟩
  have hr₀ := (abs_nonneg _).trans (hr 0 ht₀)
  have he₀ := (abs_nonneg _).trans (he 0 0 ht₀ 0 ht₀)
  have hm' : m ≤ (m + 6*(m/8+e))/8 + r := by
    apply (speed_metric h.cont hp (by positivity)).mpr
    intro t ht
    rw [h.advance t ht]
    refine (abs_sub_le _ (push (heatIn (net A p) g v) t) _).trans (add_le_add ?_ ?_)
    · exact push_error ht (heat_cont (net_cont ha h.cont) _ h.rays.solves.cont)
        (heat_cont (net_cont ha hp) _ hc) hh
    · rw [abs_sub_comm]
      exact hr t ht
  exact ⟨fun t ht => (hd t ht).trans (by linarith only [hm']),
    fun i t ht x hx => (hu i t ht x hx).trans (by linarith only [hm'])⟩

theorem cycle_unique (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A) (hg : Initial b g)
    (h : Cycle b β A g q u) (k : Cycle b β A g p v) : EqOn q p slab ∧ Coincide u v := by
  have hh := joint_bound hb hβ ha hg h k.cont (fun _ ht => cycle_range k ht) k.rays.solves.cont
    (solution_bound hb hβ hg k.rays) k.rays (e := 0) (r := 0)
    (fun _ _ _ _ _ => by simp) (fun t ht => by rw [← k.advance t ht]; simp)
  exact ⟨fun t ht => by simpa [sub_eq_zero] using hh.1 t ht,
    fun i t ht x hx => by simpa [sub_eq_zero] using hh.2 i t ht x hx⟩

theorem cycle_residual (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A) (hg : Initial b g)
    (h : Cycle b β A g q u) (hp : Continuous p) (hs : ∀ t ∈ slab, p t ∈ slab) (w : Block)
    (he : dist w (step β (net_cont ha hp) hg w) ≤ e)
    (hr : ∀ t ∈ slab, |p t - push (heatIn (net A p) g (safe w)) t| ≤ r) :
    (∀ t ∈ slab, |q t - p t| ≤ (32*r+48*e)/25) ∧ Near u (safe w) ((4*r+56*e)/25) := by
  obtain ⟨z,hz⟩ := response_exists hb hβ (net_cont ha hp) hg
  have hh := joint_bound hb hβ ha hg h hp hs (fun i => (safe_cont w i).continuousOn)
    (safe_size w) hz (path_residual hb hβ (net_cont ha hp) hg hz w he) hr
  simpa only [show 24*(2*e) = 48*e by ring,show 28*(2*e) = 56*e by ring] using hh

end Kasumi.Bath
end
#print axioms Kasumi.Bath.cycle_exists
#print axioms Kasumi.Bath.cycle_range
#print axioms Kasumi.Bath.stored_cont
#print axioms Kasumi.Bath.heat_cont
#print axioms Kasumi.Bath.speed_metric
#print axioms Kasumi.Bath.joint_bound
#print axioms Kasumi.Bath.cycle_unique
#print axioms Kasumi.Bath.cycle_residual
