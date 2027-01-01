import bath_fixed
import bath_tube
import bath_bulk

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


structure Response (b β : ℝ) (A : ℝ → ℝ) (g : Profile) (u : Flow) : Prop where
  solves : Transport b (rateK β A g u) u
  initial : ∀ i, ∀ x ∈ slab, u i 0 x = g i x

def Coincide (u v : Flow) := ∀ i, ∀ t ∈ slab, ∀ x ∈ slab, u i t x = v i t x

variable {b β : ℝ} {A : ℝ → ℝ} {g : Profile} {u v F H : Flow}

theorem run_system (h : Response b β A g u) : RaySystem b u (drive β A g u) :=
  ⟨source_box h.solves,h.solves.boundary,h.solves.along⟩

theorem fixed_solves (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A)
    (hg : Initial b g) {w : Block} (hw : step β ha hg w = w) :
    Response b β A g (safe w) := by
  let z := run b g (drive β A g (safe w))
  have hc : Coincide (safe w) z := by
    intro i t ht x hx
    let a : Square := (⟨t,ht⟩,⟨x,hx⟩)
    have he : readBlock w i t x = z i t x :=
      (read_at w a i).trans (congrArg (fun y : Block => y a i) hw.symm)
    have hd := abs_le.mp (step_size hβ hb ha hg w i t ht x hx)
    rw [safe,he,cap,min_eq_right hd.2,max_eq_right hd.1]
  refine ⟨⟨fun i => (safe_cont w i).continuousOn,
    (rate_continuous β ha g (safe_cont w)).continuousOn,?_,?_⟩,?_⟩
  · intro t ht i
    have hv : trace (safe w) t = trace z t := funext fun j => hc j t ht 1 ⟨zero_le_one,le_rfl⟩
    rw [hc i t ht 0 ⟨le_rfl,zero_le_one⟩,hv]
    exact run_boundary hg _ ht i
  · intro i s hs x hx r hr h₁ h₂
    rw [hc i (s+r) ⟨add_nonneg hs.1 hr.1,h₁⟩ (x+r) ⟨add_nonneg hx.1 hr.1,h₂⟩,hc i s hs x hx]
    exact run_along b g (drive_cont β ha g (safe_cont w)) i s hs x hx r hr h₁ h₂
  · intro i x hx
    rw [hc i 0 ⟨le_rfl,zero_le_one⟩ x hx]
    simp [z,run,hx.1,direct,lineInt]

theorem response_exists (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A)
    (hg : Initial b g) : ∃ u, Response b β A g u := by
  obtain ⟨w,hw,_⟩ := block_exists hβ hb ha hg
  exact ⟨_,fixed_solves hb hβ ha hg hw⟩

theorem ray_diff (h : RaySystem b u F) (k : RaySystem b v H) :
    RaySystem b (u-v) (F-H) := by
  refine ⟨fun i => (h.cont i).sub (k.cont i),?_,?_⟩
  · intro t ht i
    simp only [Pi.sub_apply,h.boundary t ht,k.boundary t ht]
    fin_cases i <;> simp [scatter,trace,turn] <;> ring
  · intro i s hs x hx r hr h₁ h₂
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm,h.along i s hs x hx r hr h₁ h₂,k.along i s hs x hx r hr h₁ h₂,
      intervalIntegral.integral_sub ((ray_slice (h.cont i) hs hx h₁ h₂).intervalIntegrable_of_Icc hr.1)
        ((ray_slice (k.cont i) hs hx h₁ h₂).intervalIntegrable_of_Icc hr.1)]

theorem uniform_estimate {d e : ℝ} (hb : b ∈ slab) (h : RaySystem b u F)
    (hc : Controlled F e) (hi : ∀ i, ∀ x ∈ slab, |u i 0 x| ≤ d) :
    Controlled u (d+e) := by
  intro i t ht x hx
  have ht' : 0+t ≤ 1 := by simpa using ht.2
  have he := (abs_nonneg _).trans (hc i t ht x hx)
  have hm := mul_le_of_le_one_left he ht.2
  rcases le_total t x with ht₁|ht₁
  · have hz := tube_forward h hc le_rfl ht.1 ht' ht₁ hx.2 i
    rw [zero_add] at hz
    linarith only [(abs_sub_abs_le_abs_sub _ _).trans hz,hm,
      hi i (x-t) ⟨sub_nonneg.mpr ht₁,by linarith only [hx.2,ht.1]⟩]
  · have hz := tube_turn h hb hc le_rfl hx.1 ht₁ ht' i
    rw [zero_add] at hz
    have ha := scatter_size hb (v := fun j => u j 0 (1-(t-x))) (d := d)
      (fun j => hi j _ ⟨by linarith only [ht.2,hx.1],by linarith only [ht₁]⟩) i
    linarith only [ha,(abs_sub_abs_le_abs_sub _ _).trans hz,hm]

theorem metric_estimate (hc : ∀ i, Box 0 1 1 (u i)) (hd : ∀ i, Box 0 1 1 (v i))
    {d : ℝ} (h : 0 ≤ d) : dist (readOn u hc) (readOn v hd) ≤ d ↔ Near u v d := by
  rw [ContinuousMap.dist_le h]
  constructor
  · intro he i t ht x hx
    have a := (dist_pi_le_iff h).mp (he (⟨t,ht⟩,⟨x,hx⟩)) i
    rw [Real.dist_eq] at a
    exact a
  · intro he z
    apply (dist_pi_le_iff h).mpr
    intro i
    rw [Real.dist_eq]
    exact he i _ z.1.property _ z.2.property

theorem solution_bound (hb : b ∈ slab) (hβ : β ∈ slab)
    (hg : Initial b g) (h : Response b β A g u) : Controlled u 1 := by
  have hz : ∀ i, Box 0 1 1 ((0 : Flow) i) := fun _ => continuousOn_const
  let m := dist (readOn u h.solves.cont) (readOn 0 hz)
  have hm : 0 ≤ m := dist_nonneg
  have h₀ : Controlled u m := by
    simpa only [Near,Pi.zero_apply,sub_zero,Controlled] using
      (metric_estimate h.solves.cont hz hm).mp le_rfl
  have h₁ := uniform_estimate hb (run_system h) (drive_size hβ A g h₀)
    (d := 7/8) (fun i x hx => by rw [h.initial i x hx]; exact hg.size i x hx)
  have h₂ : m ≤ 7/8 + m/8 := by
    apply (metric_estimate h.solves.cont hz (by positivity)).mpr
    simpa only [Near,Pi.zero_apply,sub_zero,Controlled] using h₁
  intro i t ht x hx
  linarith only [h₂,h₀ i t ht x hx]

theorem response_unique (hb : b ∈ slab) (hβ : β ∈ slab) (hg : Initial b g)
    (h : Response b β A g u) (k : Response b β A g v) : Coincide u v := by
  let m := dist (readOn u h.solves.cont) (readOn v k.solves.cont)
  have hm : 0 ≤ m := dist_nonneg
  have he := (metric_estimate h.solves.cont k.solves.cont hm).mp le_rfl
  have hr := drive_error hβ A g h.solves.cont k.solves.cont
    (solution_bound hb hβ hg h) (solution_bound hb hβ hg k) he
  have hs := uniform_estimate hb (ray_diff (run_system h) (run_system k))
    (e := m/2) hr (d := 0) (fun i x hx => by simp [h.initial i x hx,k.initial i x hx])
  have hh : m ≤ 0 + m/2 := (metric_estimate h.solves.cont k.solves.cont (by positivity)).mpr hs
  intro i t ht x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((he i t ht x hx).trans (by linarith only [hh])))

end Kasumi.Bath
end
#print axioms Kasumi.Bath.run_system
#print axioms Kasumi.Bath.fixed_solves
#print axioms Kasumi.Bath.response_exists
#print axioms Kasumi.Bath.ray_diff
#print axioms Kasumi.Bath.uniform_estimate
#print axioms Kasumi.Bath.metric_estimate
#print axioms Kasumi.Bath.solution_bound
#print axioms Kasumi.Bath.response_unique
