import BandPivotGain

/-! A pole itself certifies an observable direction. This implication
does not require an SPD hypothesis or a dimension bound. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {A : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {l : V →ₗ[ℝ] ℝ} {z w b : V} {β c c₀ : ℝ}
variable {P : Scheme V}
variable (hs : Split P.S P.C A D T) (hb : Base A P.H P.m z) (he : project P.m z (A P.e)=0)
    (hr : ∀ v, project P.m z (A v)=0 → ∃ t : ℝ, v=t•P.e)
    (hl : P.pinnedAt l) (hw : P.C w=P.e) (hd : P.pivot β≠0)
    (hα : P.alpha≠0)
open Module FullKrylov
variable (hm : P.m z≠0) (h0 : P.m (load P.S b P.e c₀)=0)
    (hS : Function.Injective P.S) (hC : Function.Injective P.C)
    {j : W →ₗ[ℝ] ℝ} (ha : j (P.axis T)≠0) (hu : j (T w)≠0)

include hb hr hl hm in
theorem functional (D : W →ₗ[ℝ] V) :
    (P.eta.comp P.H).comp (P.F z D)=P.g D := by
  have hz := kills hr (by rw [hl.1]; norm_num : l P.e≠0) hm hb hl.2
  ext y
  simp only [Scheme.g,Scheme.F,LinearMap.comp_apply,ignores hz]

include hs hb hr hl hw hm in
theorem exceptional (h : P.F z D (T w)=0) :
    P.d=P.alpha*l w := by
  have hx := coupling hs hb hr hl hw
  rw [←functional hb hr hl hm D,LinearMap.comp_apply,h,map_zero] at hx
  exact (sub_eq_zero.mp hx.symm).symm

include hs hb hr hl hw hm in
theorem nonpositive_visible (hd' : P.d≤0) (hp : 0<P.alpha) (hk : 0<l w) :
    P.F z D (T w)≠0 := by
  intro h
  rw [exceptional hs hb hr hl hw hm h] at hd'
  exact (not_le.mpr (mul_pos hp hk)) hd'

theorem dimension_cap [FiniteDimensional ℝ V] (hm' : P.m z≠0) (D : W →ₗ[ℝ] V) :
    finrank ℝ (LinearMap.range (P.F z D))+1 ≤ finrank ℝ V := by
  have hi : LinearMap.range (P.F z D) ≤ LinearMap.ker P.m := by
    rintro _ ⟨x,rfl⟩
    exact balanced hm' (D x)
  exact (Nat.add_le_add_right (Submodule.finrank_mono hi) 1).trans (section_dimension hm').le

def Scheme.uniformSolve (P : Scheme V) (D : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
    (z w : V) (l : V →ₗ[ℝ] ℝ) (n : ℕ) : Prop :=
    ∃ j : W →ₗ[ℝ] ℝ, j (P.axis T)≠0 ∧ j (T w)≠0 ∧
      ∀ (γ : ℝ), 0<γ → ∀ (b : V) (y : W) (h : V → ℝ), h 0=0 → (∀ v, v≠0 → 0<h v) →
        let β := P.shift γ
        let J := project j (P.axis T)
        let s := J (P.centerRhs D T b (P.m b/P.mass))
        let L := P.common D T z j
        let Z := (P.F z D).comp J
        let M := Minimizes L s y n (h ∘ Z)
        (∃ d, M d) ∧ (∀ d, M d →
          P.S (P.pressure D β b
            (restore j (P.axis T) (T w) (P.R D T β) (P.rhs D T β b)
              (P.theta β (l w)) (y+d)))=b)

include hs hb he hr hl hw hm hS hC in
theorem nonpositive_gain [FiniteDimensional ℝ V]
    (hd' : P.d≤0) (hp : 0<P.alpha) (hk : 0<l w) (hB : 0<P.mass)
    (n : ℕ) (hn : finrank ℝ V≤n+2) : P.uniformSolve D T z w l n := by
  have hx := nonpositive_visible hs hb hr hl hw hm hd' hp hk
  obtain ⟨f,h₁,h₂⟩ := common_row hs hb he hr hl hw hp.ne' hm hS hC hx
  have hdF := Nat.le_of_add_le_add_right ((dimension_cap hm D).trans hn)
  refine ⟨f.comp (P.F z D),h₂,h₁,?_⟩
  intro γ hg b y h hz hpos
  obtain ⟨hβ,_,hδ⟩ := pivot_safe P hp hB hg
  have h₀ : P.m (load P.S b P.e (P.m b/P.mass))=0 := choose_shift hB.ne' b
  exact physical_gain hs hb he hr hl hw hδ.ne' hp.ne' hm h₀ hS hC h₂ h₁
    (add_pos_of_nonneg_of_pos hβ hk).ne' y n hdF h hz hpos

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.functional
#print axioms Kasumi.BandPivot.exceptional
#print axioms Kasumi.BandPivot.nonpositive_visible
#print axioms Kasumi.BandPivot.dimension_cap
#print axioms Kasumi.BandPivot.nonpositive_gain
