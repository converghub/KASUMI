import ImpactDesignAdversary

/-! Two different weak solutions can give indistinguishable data at every time step, layer count and stopping index. Both thermal channels are needed in the bound. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

variable {t s : ℝ} {x z : Heat}

def attainable (a b : ℝ) (x : Heat) := x ∈ Set.range (heatOf (r:=r) (c:=c) (T:=T) f v a b)

theorem inner (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Heat, (∀ i, |z i| ≤ δ) →
      let x := physicalChannels (report r f c v T a b)
      attainable (r:=r) (c:=c) (T:=T) f v a b (x+z) ∧
      attainable (r:=r) (c:=c) (T:=T) f v a b (x-z) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (physical_interior f v hr hb)
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro z hz x
  have he (y : Heat) (hy : ∀ i, |y i-x i| ≤ δ/2) :
      attainable (r:=r) (c:=c) (T:=T) f v a b y := by
    obtain ⟨q,g,hq,hg⟩ := hd (lt_of_le_of_lt ((dist_pi_le_iff (half_pos hδ).le).mpr
      (show ∀ i, dist (y i) (x i) ≤ δ/2 from fun i => by rw [Real.dist_eq]; exact hy i))
      (half_lt_self hδ))
    exact ⟨⟨(q,g),hq⟩,hg⟩
  exact ⟨he _ (fun i => by rw [Pi.add_apply,add_sub_cancel_left]; exact hz i),
    he _ (fun i => by rw [Pi.sub_apply,sub_right_comm,sub_self,zero_sub,abs_neg]; exact hz i)⟩

def center (T p : ℝ) (x : Heat) := response T p x

def indistinct (hp : 0 < p) (a b t s : ℝ) (x z : Heat) :=
  ∃ w : Case r f c v T, heatOf f v a b w = z ∧
    ∀ i, |center T p x i-record f v hp a b w i| = refined t s i

theorem twins (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t ≤ δ → s ≤ δ →
      let z := extreme p t s
      let x := physicalChannels (report r f c v T a b)
      indistinct (r:=r) (c:=c) (T:=T) f v hp a b t s x (x+z) ∧
      indistinct (r:=r) (c:=c) (T:=T) f v hp a b t s x (x-z) := by
  obtain ⟨D,hD,hw⟩ := inner f v hr hb
  refine ⟨D/(17+2/p),by positivity,?_⟩
  intro t s ht hs htt hss z x
  obtain ⟨⟨w,hw⟩,⟨u,hu⟩⟩ := hw z (fun i => (size hp ht hs i).trans (small hp hD.le htt hss))
  refine ⟨⟨w,hw,fun i => ?_⟩,⟨u,hu,fun i => ?_⟩⟩
  · rw [matched_record f v hp hb,hw]
    change |scalar T p i x-scalar T p i (x+z)| = _
    rw [map_add,sub_add_cancel_left,abs_neg]
    exact saturation hp T ht hs i
  rw [matched_record f v hp hb,hu]
  change |scalar T p i x-scalar T p i (x-z)| = _
  rw [map_sub,sub_sub_cancel]
  exact saturation hp T ht hs i

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.inner
#print axioms Kasumi.Impact.Port.Design.twins
