import medium_ann_load_match
import medium_ann_load_stress

/-! Local dynamics under a prescribed pressure difference. The ambient
fluid pressure fixes the common stress gauge. The result does not solve
the exterior gas equations for an arbitrary pressure controller. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set Driven
open scoped Topology

def LoadEvolution (d : LoadModel) (p : Jet → ℝ) (P : ℝ → ℝ)
    (z : Jet) (τ : ℝ) (x : ℝ → Jet) : Prop :=
  x 0 = z ∧ ∀ u ∈ Icc 0 τ, 0 < (x u).2.1 ∧ ∃ a T U,
    HasDerivAt x (1,2*(x u).2.2,a) u ∧
      LoadBalance d (x u).2.1 (x u).2.2 a (P u) (p (x u)) T U

variable {d : LoadModel}

theorem load_equivalent (hL : 0 < d.L) (hA : 0 < d.A)
    (hl : 0 < d.ρl) (hs : 0 < d.ρs) (p : Jet → ℝ) (P : ℝ → ℝ)
    (z : Jet) (τ : ℝ) (x : ℝ → Jet) :
    LoadEvolution d p P z τ x ↔ Path (loadFlow d p) loadDomain z τ x := by
  constructor
  · rintro ⟨hi,hx⟩
    refine ⟨hi,?_⟩
    intro u hu
    obtain ⟨hq,a,T,U,hd,hb⟩ := hx u hu
    have hm := load_mass_pos hL hA hl hs hq
    have he := (load_reduction hL hA hq _ _ _ _).mp ⟨T,U,hb⟩
    refine ⟨hq,?_⟩
    rw [loadFlow,loadAccel,he,add_sub_cancel_right,mul_div_cancel_left₀ _ hm.ne']
    exact hd
  · rintro ⟨hi,hx⟩
    refine ⟨hi,?_⟩
    intro u hu
    obtain ⟨hq,hd⟩ := hx u hu
    change 0 < (x u).2.1 at hq
    have hm := load_mass_pos hL hA hl hs hq
    obtain ⟨T,U,hb⟩ := (load_reduction hL hA hq (x u).2.2
      (loadAccel d p (x u)) (P u) (p (x u))).mpr (by
        rw [loadAccel,mul_div_cancel₀ _ hm.ne',sub_add_cancel])
    exact ⟨hq,_,T,U,hd,hb⟩

structure LoadLaws (d : LoadModel) : Prop where
  positive : ∀ Q, 0 < Q → 0 < loadMass d Q
  reduction : ∀ p P z τ x, LoadEvolution d p P z τ x ↔
    Path (loadFlow d p) loadDomain z τ x
  existsPath : ∀ p, SmoothLoad p → ∀ z ∈ loadDomain,
    ∃ τ > 0, ∃ x, ∀ P, LoadEvolution d p P z τ x
  unique : ∀ p, SmoothLoad p → ∀ P P' z τ x y,
    LoadEvolution d p P z τ x → LoadEvolution d p P' z τ y → EqOn x y (Icc 0 τ)
  controller : ∃ p, SmoothLoad p ∧ ∀ P t, p (loadState d.b t) = matchedForce d P t
  matched : ∀ p P t τ, 0 < t →
    (∀ u ∈ Icc 0 τ, p (loadState d.b (t+u)) = matchedForce d P (t+u)) →
    Path (loadFlow d p) loadDomain (loadState d.b t) τ (fun u => loadState d.b (t+u))
  matchedUnique : ∀ p, SmoothLoad p → ∀ P t τ, 0 < t →
    (∀ u ∈ Icc 0 τ, p (loadState d.b (t+u)) = matchedForce d P (t+u)) →
    ∀ g x, LoadEvolution d p g (loadState d.b t) τ x →
      EqOn x (fun u => loadState d.b (t+u)) (Icc 0 τ)

theorem prescribed_load {b L A ρl ρs : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hA : 0 < A) (hl : 0 < ρl) (hs : 0 < ρs) (α μ G η : ℝ) :
    LoadLaws ⟨b,L,A,ρl,ρs,α,μ,G,η⟩ := by
  let m : LoadModel := ⟨b,L,A,ρl,ρs,α,μ,G,η⟩
  have equiv := load_equivalent (d:=m) hL hA hl hs
  have lip := fun {p} (hp : SmoothLoad p) z hz => load_lip (d:=m) hL hA hl hs hp (z:=z) hz
  have matchPath := fun {p P t τ} (ht : 0 < t) he =>
    load_matched (d:=m) (p:=p) (P:=P) (T:=τ) hb hL hA hl hs ht he
  refine ⟨fun _ hq => load_mass_pos (d:=m) hL hA hl hs hq, equiv, ?_, ?_, ?_,
    fun _ _ _ _ ht he => matchPath ht he, ?_⟩
  · intro p hp z hz
    have ho : IsOpen loadDomain := isOpen_lt continuous_const continuous_snd.fst
    obtain ⟨τ,hτ,x,hx⟩ := local_path ho (lip hp) hz
    exact ⟨τ,hτ,x,fun P => (equiv p P z τ x).mpr hx⟩
  · intro p hp P P' z τ x y hx hy
    exact path_unique (lip hp) ((equiv p P z τ x).mp hx) ((equiv p P' z τ y).mp hy)
  · refine ⟨fun z => loadMass m z.2.1*slope b z.1 + resistance m z.2.1 z.2.2, ?_,
      fun P t => (load_force (d:=m) hL hA P t).symm⟩
    intro z hz
    obtain ⟨hm,hr⟩ := load_smooth (d:=m) hL hA hz
    have ht : ContDiffAt ℝ 1 (fun w : Jet => w.1) z := contDiff_fst.contDiffAt
    have hc : ContDiffAt ℝ 1 (fun _ : Jet => 6*b^2) z := contDiffAt_const
    exact (hm.mul (hc.mul (ht.pow 2))).add hr
  · intro p hp P t τ ht he g x hx
    exact path_unique (lip hp) ((equiv p g _ τ x).mp hx) (matchPath ht he)

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.load_equivalent
#print axioms Kasumi.FreeBoundary.Medium.Annulus.prescribed_load
