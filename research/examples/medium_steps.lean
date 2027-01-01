import medium_step
import medium_reduction
import medium_certificate
import medium_mass

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The derivative set is allowed to include uncertainty in the system coefficients. -/
def PanelWith (F : State H → State H) (W : Set (State H)) (h : ℝ) (X V : Set (State H)) :=
  0 ≤ h ∧ ∃ U D : Set (State H), IsOpen U ∧ IsClosed D ∧ Convex ℝ D ∧
    X ⊆ U ∧ MapsTo F U D ∧ D ⊆ W ∧
    (∀ z ∈ X, ∀ s ∈ Icc 0 h, ∀ w ∈ D, z + s • w ∈ U) ∧
    ∀ z ∈ X, ∀ w ∈ D, z + h • w ∈ V

inductive PanelsWith (F : State H → State H) (W : Set (State H)) :
    Set (State H) → ℝ → Set (State H) → Prop
  | initial (X) : PanelsWith F W X 0 X
  | next {X Y Z t h} (prev : PanelsWith F W X t Y) (box : PanelWith F W h Y Z) :
      PanelsWith F W X (t+h) Z

abbrev Panel (F : State H → State H) := PanelWith F univ
abbrev Panels (F : State H → State H) := PanelsWith F univ

variable {X V W : Set (State H)} {T : ℝ}
    [CompleteSpace H] {F : State H → State H} {x : ℝ → State H}

/-- A common constraint on derivative boxes controls every instant,
including the initial time whenever a positive interval is covered. -/
theorem swept_bound
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t)
    (hd : ∀ t, 0 ≤ t → ContinuousAt F (x t))
    (hs : x 0 ∈ X) (h : PanelsWith F W X T V) :
    0 ≤ T ∧ x T ∈ V ∧ (0 < T → ∀ t ∈ Icc 0 T, F (x t) ∈ W) := by
  induction h with
  | initial => exact ⟨le_rfl,hs,fun h => False.elim (lt_irrefl _ h)⟩
  | @next Y Z t h _ box ih =>
    obtain ⟨hp,U,D,hu,hc,hv,hy,hm,hw,hU,hV⟩ := box
    have ha := ih.1
    have hb : t ≤ t+h := le_add_of_nonneg_right hp
    have he := step_enclosure (y:=x) (d:=fun s => F (x s)) hb hu hc hv
      (fun s h => hx s (ha.trans h.1))
      (fun s h => ((hd s (ha.trans h.1)).comp
        (f:=x) (hx s (ha.trans h.1)).continuousAt).continuousWithinAt)
      (hy ih.2.1) (fun _ _ h => hm h)
      (by simpa only [add_sub_cancel_left] using hU _ ih.2.1)
      (V:=Z) (by simpa only [add_sub_cancel_left] using hV _ ih.2.1)
    refine ⟨ha.trans hb,he.2,fun _ s hs => ?_⟩
    rcases lt_or_ge s t with hst|hst
    · exact ih.2.2 (hs.1.trans_lt hst) _ ⟨hs.1,hst.le⟩
    · exact hw (hm (he.1 s ⟨hst,hs.2⟩))

theorem panel_bound (hx : ∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t)
    (hd : ∀ t, 0 ≤ t → ContinuousAt F (x t))
    (hs : x 0 ∈ X) (h : Panels F X T V) : 0 ≤ T ∧ x T ∈ V :=
  ⟨(swept_bound hx hd hs h).1,(swept_bound hx hd hs h).2.1⟩

end

variable {b : Body} {g : ℝ≥0} {X V : Set (State ℝ)} {T : ℝ}

theorem validated_motion (x : ℝ → State ℝ) (hx : ∀ t, 0 ≤ t → Weak (lakeSystem b g) 1 0 t x)
    (hs : start (1:ℝ) 0 ∈ X)
    (h : Panels (oscillator (momentM b) (momentA b) (momentB b) g) X T V) :
    x T ∈ V := by
  simp_rw [← show field (lakeSystem b g) =
    oscillator (momentM b) (momentA b) (momentB b) g from funext (reduced b g)] at h
  have hd := fun t ht => (weak_iff.mp (hx t ht)).2 t (right_mem_Icc.mpr ht)
  exact (panel_bound (x:=x) (fun t ht => (hd t ht).2)
    (fun t ht => (field_lip _ _ (hd t ht).1).at_continuous)
    (by rw [(hx _ le_rfl).1]; exact hs) h).2

theorem surface_error (u w e : ℝ) (h : |u-w| ≤ e) (z : ℝ) (hz : |z| ≤ 1) :
    |profile z*u - profile z*w| ≤ 2*e ∧ |2*z*u - 2*z*w| ≤ 2*e := by
  have he : |profile z| ≤ 2 := by
    unfold profile
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_abs z,abs_nonneg z]
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_mul 2,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact ⟨mul_le_mul he h (abs_nonneg _) (by norm_num),
    mul_le_mul (by linarith) h (abs_nonneg _) (by norm_num)⟩

theorem water_signal (g : ℝ≥0) :
    ∃ x, (∀ t, 0 ≤ t → Weak (lakeSystem lake g) 1 0 t x) ∧
      ∃ r > (0:ℝ), ∀ t ∈ Ioo 0 r, Activated (x t) ∧
        (∀ z : ℝ, |z| ≤ 1 →
          Benchmark.point z (profile z * (x t).1) ∈
            frontier (place (lakeSystem lake g).L (x t).1 '' lake.liquid) ∩
            frontier (place (lakeSystem lake g).L (x t).1 '' lake.gas) ∧
          profile z * (x t).1 < profile z) ∧
        Weak (lakeSystem (relaxed lake) g) 1 0 t (fun _ => start 1 0) := by
  obtain ⟨x,hx⟩ := global_path (lakeSystem lake g) (shear_triangular profile profile_smooth) 1 0
  obtain ⟨r,hr,h⟩ := release lake profile profile_smooth g immersed hx
  refine ⟨x,hx,r,hr,fun t ht => ⟨h t ht,fun z hz =>
    ⟨bent_surface _ hz,?_⟩, no_motion lake profile profile_smooth g t⟩⟩
  exact mul_lt_of_lt_one_right (by unfold profile; positivity) (h t ht).1

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.swept_bound
#print axioms Kasumi.FreeBoundary.Medium.panel_bound
#print axioms Kasumi.FreeBoundary.Medium.validated_motion
#print axioms Kasumi.FreeBoundary.Medium.surface_error
#print axioms Kasumi.FreeBoundary.Medium.water_signal
