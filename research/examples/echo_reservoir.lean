import echo_solve
import echo_jump

noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath


variable {d : Program} {β s t : ℝ} {c : Release.Branch} {w : History} {u : Flow}
abbrev Experiment (d : Program) (c : Release.Branch) (β : ℝ) (w : History) (u : Flow) :=
  Run d (mix c) β packet w u
def generated (d : Program) (w : History) (u : Flow) (t : ℝ) :=
  shock (signal d w) t + startE packet - storeE u t

theorem front_window (a : Signal) (ht : t ∈ slab) :
    front a t ∈ Icc (2*t/3) (4*t/5) := by
  have he := primitive_increment a (foot_mem a zero_le_one ht).1
  have hz : primitive a 0 = 0 := by simp [primitive]
  have hk := incident_front a t
  unfold front at *
  constructor <;> linarith only [he.1,he.2,hz,hk]

theorem shock_window (a : Signal) (ht : t ∈ slab) :
    shock a t ∈ Icc (0.0014*t) (0.05*t/3) := by
  have hx := (foot_mem a zero_le_one ht).1
  have hl := intervalIntegral.integral_mono_on hx (intervalIntegrable_const (c := (0.007:ℝ)))
    ((generation_cont a).intervalIntegrable 0 _ (μ := volume))
    (fun x _ => (generation_range (a.range x)).1)
  have hu := intervalIntegral.integral_mono_on hx
    ((generation_cont a).intervalIntegrable 0 _ (μ := volume))
    (intervalIntegrable_const (c := (0.05:ℝ))) (fun x _ => (generation_range (a.range x)).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  unfold shock
  constructor <;> linarith only [hl,hu,incident_front a t,(front_window a ht).1,(front_window a ht).2]

theorem shock_mono (a : Signal) : Monotone (shock a) := by
  intro s t h
  have hm : foot a 1 s ≤ foot a 1 t := by
    apply (clock_strict a zero_le_one).le_iff_le.mp
    rwa [clock_foot a zero_le_one,clock_foot a zero_le_one]
  have hn := intervalIntegral.integral_nonneg (μ := volume)
    (f := fun z => generation (a.a z)) hm
    (fun z _ => le_trans (by norm_num) (generation_range (a.range z)).1)
  unfold shock
  rwa [← intervalIntegral.integral_interval_sub_left
    ((generation_cont a).intervalIntegrable 0 _) ((generation_cont a).intervalIntegrable 0 _),
    sub_nonneg] at hn

theorem gross_range (hβ : β ∈ slab) (h : Experiment d c β w u) (ht : t ∈ slab) :
    generated d w u t ∈ Icc (0.0014*t) 0.12 := by
  have hk := energy_falls h.rays.solves (mix_range c)
    (fun s _ => le_trans (by norm_num) (rate_window hβ _ _ _ s).1)
  have hm := hk ⟨le_rfl,zero_le_one⟩ ht ht.1
  rw [(zero_store h.rays).1,packet_energy] at hm
  have hz : 0 ≤ storeE u t := Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  have ha := shock_window (signal d w) ht
  rw [generated,packet_energy]
  constructor <;> linarith only [hz,hm,ha.1,ha.2,ht.2]

theorem heat_identity (h : Experiment d c β w u) (ht : t ∈ slab) :
    w ⟨t,ht⟩ = generated d w u t - spent d w t := by
  rw [h.closed]
  simp only [heatIn,input,generated]
  ring

theorem boost_le (d : Program) (w : History) (ht : t ∈ slab) :
    boost d w t ≤ clip (w ⟨t,ht⟩) := by
  rw [boost,trial,show clipAt t = ⟨t,ht⟩ from Subtype.ext (unclip ht)]
  exact mul_le_of_le_one_left (clipped _).1
    ((mul_le_of_le_one_left (clipped t).1 d.enabled.2).trans (clipped t).2)

theorem spent_nonneg (d : Program) (w : History) (ht : t ∈ slab) : 0 ≤ spent d w t :=
  intervalIntegral.integral_nonneg ht.1 (fun s _ => (power_range d w s).1)

theorem available (hβ : β ∈ slab) (h : Experiment d c β w u) (ht : t ∈ slab) :
    w ⟨t,ht⟩ ∈ Icc (0.95*generated d w u t) (generated d w u t) := by
  have hk := energy_falls h.rays.solves (mix_range c)
    (fun s _ => le_trans (by norm_num) (rate_window hβ _ _ _ s).1)
  have hz : 0 ≤ generated d w u t := (mul_nonneg (by norm_num) ht.1).trans (gross_range hβ h ht).1
  have hp (s : ℝ) (hs : s ∈ Icc 0 t) : power d w s ≤ generated d w u t/20 := by
    have hx : s ∈ slab := ⟨hs.1,hs.2.trans ht.2⟩
    have he : generated d w u s ≤ generated d w u t :=
      sub_le_sub (add_le_add (shock_mono _ hs.2) le_rfl) (hk hx ht hs.2)
    refine (power_range d w s).2.trans (div_le_div_of_nonneg_right
      ((boost_le d w hx).trans (max_le hz ((min_le_right _ _).trans ?_))) (by norm_num))
    rw [heat_identity h hx]
    exact (sub_le_self _ (spent_nonneg d w hx)).trans he
  have hi := intervalIntegral.integral_mono_on ht.1
    ((power_cont d w).intervalIntegrable 0 t (μ := volume)) (intervalIntegrable_const (c := generated d w u t/20)) hp
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hi
  rw [heat_identity h ht]
  refine ⟨?_,sub_le_self _ (spent_nonneg d w ht)⟩
  unfold spent
  linarith only [hi,mul_le_of_le_one_left hz ht.2]

theorem temperature (hβ : β ∈ slab) (h : Experiment d c β w u) (ht : t ∈ slab) :
    w ⟨t,ht⟩ ∈ Icc (0.00133*t) 0.12 := by
  have hg := gross_range hβ h ht
  have ha := available hβ h ht
  constructor <;> linarith only [ha.1,ha.2,hg.1,hg.2]

end Kasumi.Echo
end
#print axioms Kasumi.Echo.front_window
#print axioms Kasumi.Echo.shock_window
#print axioms Kasumi.Echo.shock_mono
#print axioms Kasumi.Echo.gross_range
#print axioms Kasumi.Echo.heat_identity
#print axioms Kasumi.Echo.boost_le
#print axioms Kasumi.Echo.spent_nonneg
#print axioms Kasumi.Echo.available
#print axioms Kasumi.Echo.temperature
