import ImpactAtlasBlend
import ImpactAtlasAgree

/-! One observer sequence attains all local signs simultaneously, almost
everywhere with respect to the bulk and every exposed surface measure. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {α : Type} {p : Patch α} {V : α → Scalar} {F : Edge α → ℝ}
    {A B : Set X} {u v : ℕ → Scalar}

def Follows (u : ℕ → Scalar) (x : X) (c : ℝ) :=
  ∀ᶠ n in atTop, c * u n x = |c|

def Aligned (p : Patch α) (A : Set X) (V : α → Scalar) (F : Edge α → ℝ)
    (u : ℕ → Scalar) :=
  OnBulk (fun a x => Follows u x (V a x)) p A ∧
  OnEdges (fun e => Follows u (point e) (F e)) p A

theorem follows_transfer {x : X} {c : ℝ} (h : Follows u x c)
    (he : ∀ᶠ n in atTop, v n x = u n x) : Follows v x c := by
  filter_upwards [h,he] with n hn en
  rw [en,hn]

theorem edges_local {P Q : Edge α → Prop}
    (h : OnEdges P p A) (hs : B ⊆ A) (hp : ∀ e, point e ∈ B → P e → Q e) :
    OnEdges Q p B := by
  induction p generalizing A B with
  | leaf a => trivial
  | split g l r hl hr =>
    rw [OnEdges] at h ⊢
    refine ⟨hl h.1 (inter_subset_inter hs (Subset.refl _) : B ∩ side g (-1) ⊆ _) ?_,
      hr h.2.1 (inter_subset_inter hs (Subset.refl _) : B ∩ side g 1 ⊆ _) ?_,?_⟩
    · exact fun e he => hp e he.1
    · exact fun e he => hp e he.1
    filter_upwards [h.2.2] with y hy hb
    exact hp _ hb (hy (hs hb))

theorem aligned_transfer (h : Aligned p A V F u) (hs : B ⊆ A)
    (he : ∀ x ∈ B, ∀ᶠ n in atTop, v n x = u n x) : Aligned p B V F v :=
  ⟨h.1.mono fun x hx hb => follows_transfer (hx (hs hb)) (he x hb),
    edges_local h.2 hs fun _ hb hp => follows_transfer hp (he _ hb)⟩

theorem polar_sequence (hv : Every (fun a => Nice (V a)) p) (hf : RegularFaces F p) :
    ∃ u, (∀ n, Mask (u n)) ∧ Aligned p A V F u := by
  induction p generalizing A with
  | leaf a =>
    obtain ⟨u,hu,he⟩ := align (show Nice (V a) from hv).meas
    exact ⟨u,hu,he.mono (fun _ hx _ => hx),trivial⟩
  | split g l r hl hr =>
    rw [RegularFaces] at hf
    rw [Every] at hv
    obtain ⟨L,ul,el⟩ := hl (A := A) hv.1 hf.1
    obtain ⟨R,ur,er⟩ := hr (A := A) hv.2 hf.2.1
    obtain ⟨a,ua,ea⟩ := align hf.2.2.meas
    let w := blend3 g L R a
    have bl : Aligned l (A ∩ side g (-1)) V F w :=
      aligned_transfer el inter_subset_left (fun _ hx => blend3_left g hx.2)
    have br : Aligned r (A ∩ side g 1) V F w :=
      aligned_transfer er inter_subset_left (fun _ hx => blend3_right g hx.2)
    refine ⟨w,fun n => blend3_ok g n ul ur ua,bulk_iff.mpr ⟨bl.1,br.1⟩,bl.2,br.2,?_⟩
    filter_upwards [ea] with y hy _
    simpa only [Follows,w,point,meet,blend3_face,Function.comp_apply] using hy

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.follows_transfer
#print axioms Kasumi.Impact.Atlas.edges_local
#print axioms Kasumi.Impact.Atlas.aligned_transfer
#print axioms Kasumi.Impact.Atlas.polar_sequence
