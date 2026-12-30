import ImpactDesignRank

/-! Even arbitrary adaptive choices of step counts and iteration budgets cannot replace either thermal chamber. Five scalar readings attain the price of infinitely many. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

variable {t s : ℝ} {x : Heat}

theorem mandatory {tree : Survey Channel l}
    (h : Function.Injective (route T p x tree)) :
    .flat ∈ Set.range (visited (response T p x) .flat tree) ∧
    .wide ∈ Set.range (visited (response T p x) .flat tree) := by
  let q := visited (response T p x) .flat tree
  let z (d : ℝ) : Heat := ![-(1+d),0,0,0,1]
  have hw (d : ℝ) : ¬ ∀ i, response T p (z d) (q i) = 0 := by
    intro he
    have he' : route T p x tree (z d) = 0 := funext he
    have hh : z d = 0 := h (he'.trans (map_zero _).symm)
    exact one_ne_zero (congrFun hh 4)
  constructor
  · by_contra hf
    refine hw p (fun i => ?_)
    cases hq : q i with
    | flat => exact False.elim (hf ⟨i,hq⟩)
    | wide =>
      change -(1+p)+(1+p)*(0+0+0+1) = 0
      ring
    | output d =>
      change _*(0:ℝ)-threshold _ _ 0 0 = _
      simp [threshold]
  by_contra hf
  refine hw 0 (fun i => ?_)
  cases hq : q i with
  | wide => exact False.elim (hf ⟨i,hq⟩)
  | flat =>
    change -(1+0)+(0+0+0+1:ℝ) = 0
    ring
  | output d =>
    change _*(0:ℝ)-threshold _ _ 0 0 = _
    simp [threshold]

theorem price_inclusion (t : ℝ) (hs : 0 ≤ s) : refined t s ≤ charge t s := by
  intro i
  cases i with
  | flat | wide => exact le_rfl
  | output d => exact mul_le_of_le_one_left hs (face_bounds d.layers).2

theorem charge_pos (ht : 0 ≤ t) (hs : 0 ≤ s) : 0 ≤ refined t s := by
  intro i
  cases i with
  | flat | wide => exact ht
  | output d => exact mul_nonneg (face_bounds d.layers).1.le hs

def preset (T p : ℝ) (d : Grid) : Survey Channel 5 :=
  staticSurvey (plan T) (fun y => result T p y d)

theorem preset_bound (hp : 0 < p) (hb : Band c a b) (d : Grid)
    (ht : 0 ≤ t) (hs : 0 ≤ s) {e} (he : e ≤ charge t s) :
    performs r f c v hp T a b d (preset T p d) e (ceiling p t s) := by
  intro w y hy i
  rw [preset,static_run]
  exact finite_upper f v hp hb ht hs w _ (fun i => (hy _).trans (he (plan T i))) d i

theorem five (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t ≤ δ → s ≤ δ →
      ∀ e, refined t s ≤ e → e ≤ charge t s →
      IsLeast (market r f c v hp T a b e) (ceiling p t s) ∧
      ∀ d, IsLeast {l | ∃ tree : Survey Channel l,
        performs r f c v hp T a b d tree e (ceiling p t s)} 5 ∧
      ∀ l (tree : Survey Channel l), performs r f c v hp T a b d tree e (ceiling p t s) →
        let path := visited (response T p (physicalChannels (report r f c v T a b))) .flat tree
        .flat ∈ Set.range path ∧ .wide ∈ Set.range path := by
  obtain ⟨D,hD,hd⟩ := deficient f v hp hr hb
  obtain ⟨A,hA,ha⟩ := minimax f v hp hr hb
  refine ⟨min A (D/2/(17+2/p)),by positivity,?_⟩
  intro t s ht hs htt hss e he he'
  rw [le_min_iff] at htt hss
  refine ⟨(ha t s ht hs htt.1 hss.1 e he he').2,fun d => ?_⟩
  have hi (l) (tree : Survey Channel l)
      (h : performs r f c v hp T a b d tree e (ceiling p t s)) :
      Function.Injective (route T p (physicalChannels (report r f c v T a b)) tree) := by
    by_contra hn
    exact (not_le.mpr (lt_of_le_of_lt (small hp (half_pos hD).le htt.2 hss.2) (half_lt_self hD)))
      (hd l tree d e _ ((charge_pos ht hs).trans he) h hn)
  refine ⟨⟨⟨_,preset_bound f v hp hb d ht hs he'⟩,?_⟩,fun l tree h => mandatory (hi l tree h)⟩
  rintro l ⟨tree,h⟩
  exact le_of_not_gt (fun hl => short_path hl _ (hi l tree h))

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.mandatory
#print axioms Kasumi.Impact.Port.Design.price_inclusion
#print axioms Kasumi.Impact.Port.Design.charge_pos
#print axioms Kasumi.Impact.Port.Design.preset_bound
#print axioms Kasumi.Impact.Port.Design.five
