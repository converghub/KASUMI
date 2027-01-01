import release_motion
import release_wedge
import release_surface_box
import release_shear

/-! Observation limits apply to a single prediction shared by the
admissible runs. The centre need not itself be an admissible run. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def low : Branch := split 0.6 (by norm_num)

theorem endpoints_order (b : Branch) : low ≤ b ∧ b ≤ direct := by
  have h := zone b
  exact ⟨h.1,h.2⟩

theorem same_initial_position (b : Branch) (X : ℝ) :
    trajectory b 0 X = X + (x-1)*ramp X 0 := by
  have ht : 0 ≤ hit b := by linarith only [(arrival b).1.1]
  rw [trajectory,if_pos ht,place,common_trace]
  simp [weighted,start,gasState,lake,far,surface,contact,stretch,point,J_base,
    recovered start_stretch]

theorem distinct_stretch {t g : ℝ} (hg : g ≤ -1) (ht : t ∈ Ioc (0:ℝ) 1) :
    Function.Injective (fun b => strainAt b g t) := by
  intro a b h
  have hx : 2.05*t ∈ Ioc (2.04*t) (2.06*t) :=
    ⟨by linarith only [ht.1],by linarith only [ht.1]⟩
  exact Subtype.ext ((wedge a hg ht hx).symm.trans ((congrFun h (2.05*t)).trans (wedge b hg ht hx)))

theorem different_surface {t : ℝ} (ht : t ∈ Icc (0.75:ℝ) 1) :
    StrictMono (fun b => trajectory b t edge) := by
  intro a b h
  have k : t ∈ Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],ht.2⟩
  dsimp only
  rw [material_surface a k,material_surface b k]
  exact surface_rises ht.1 h

def observe (b : Branch) := trajectory b 1 edge

theorem observable : StrictMono observe := different_surface (by norm_num)

theorem extremes : observe low ∈ Icc (-0.5289680593) (-0.5289680591) ∧
    observe direct ∈ Icc (-0.5289499103) (-0.5289499101) := by
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  unfold observe
  rw [material_surface low ht,material_surface direct ht]
  exact ⟨first_surface,surface_box.1⟩

theorem two_values {l h : ℝ} (u : ℝ) : (h-l)/2 ≤ max |u-h| |u-l| := by
  have a := le_max_left |u-h| |u-l|
  have b := le_max_right |u-h| |u-l|
  linarith only [a,b,neg_le_abs (u-h),le_abs_self (u-l)]

theorem minimax_surface :
    IsLeast {r : ℝ | ∃ u : ℝ, ∀ b, |u-observe b| ≤ r}
      ((observe direct-observe low)/2) := by
  constructor
  · refine ⟨(observe direct+observe low)/2,fun b => ?_⟩
    have h := endpoints_order b
    rw [abs_le]
    constructor <;> linarith only [observable.monotone h.1,observable.monotone h.2]
  · rintro r ⟨u,h⟩
    exact (two_values u).trans (max_le (h direct) (h low))

theorem prediction :
    (∀ b, |(-0.5289589847)-observe b| ≤ 0.0000090746) ∧
    (∀ u : ℝ, ∃ b, 0.0000090744 ≤ |u-observe b|) := by
  obtain ⟨hl,hr⟩ := extremes
  constructor
  · intro b
    obtain ⟨ha,hb⟩ := endpoints_order b
    rw [abs_le]
    constructor <;> linarith only [hl.1,hr.2,observable.monotone ha,observable.monotone hb]
  · intro u
    have he : 0.0000090744 ≤ max |u-observe direct| |u-observe low| :=
      le_trans (by linarith only [hr.1,hl.2]) (two_values u)
    rcases le_max_iff.mp he with h | h
    · exact ⟨direct,h⟩
    · exact ⟨low,h⟩

theorem contact_gap {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    0.00010855 < contactP (split y hy)-contactP direct ∧
    0.00003367 < contactU direct-contactU (split y hy) := by
  have he : split y hy ≤ split 0.601 (by norm_num) := hy.2
  have ha : root (split y hy) < 0.980251486 :=
    ((root_strict.monotone he).trans last_decimal.2).trans_lt (by norm_num)
  have hb : 0.980262730 < root direct := lt_of_lt_of_le (by norm_num) direct_decimal.1
  have hl : (0.980251486:ℝ) ∈ Icc 0.978 0.982 := by norm_num
  have hr : (0.980262730:ℝ) ∈ Icc 0.978 0.982 := by norm_num
  have h : StrictAntiOn P (Icc 0.978 0.982) :=
    P_anti.mono (fun j hu => show (0.6:ℝ) ≤ j by linarith only [hu.1])
  unfold contactP contactU
  constructor
  · linarith only [marker_gap.1,h (bracket _) hl ha,h hr (bracket _) hb]
  · linarith only [marker_gap.2,D_falls (bracket _) hl ha,D_falls hr (bracket _) hb]

theorem identify_pattern {b : Branch} {u ε : ℝ} (hε : ε ≤ 0.0000085)
    (hb : |u-observe b| ≤ ε) :
    b = direct ↔ |u-observe direct| ≤ ε := by
  constructor
  · rintro rfl; exact hb
  intro h
  rcases b.property with he | he
  · exact Subtype.ext he
  have ht : (1:ℝ) ∈ Icc 0 1 := by norm_num
  have hz : observe b ≤ -0.5289670634 := by
    unfold observe
    rw [material_surface b ht]
    have hle : b ≤ split 0.601 (by norm_num) := he.2
    exact ((surface_rises (t := 1) (by norm_num)).monotone hle).trans surface_box.2.2
  linarith only [hz,extremes.2.1,(abs_le.mp hb).2,(abs_le.mp h).1,hε]

end Kasumi.Release
end
#print axioms Kasumi.Release.endpoints_order
#print axioms Kasumi.Release.same_initial_position
#print axioms Kasumi.Release.distinct_stretch
#print axioms Kasumi.Release.different_surface
#print axioms Kasumi.Release.observable
#print axioms Kasumi.Release.extremes
#print axioms Kasumi.Release.two_values
#print axioms Kasumi.Release.minimax_surface
#print axioms Kasumi.Release.prediction
#print axioms Kasumi.Release.contact_gap
#print axioms Kasumi.Release.identify_pattern
