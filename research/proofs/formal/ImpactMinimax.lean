import ImpactInformation

/-! Joint information bound. The numerical uncertainty model keeps the
two independent residual intervals and their common signed total. Its
extremes need not be trajectories of any particular discretization. -/
noncomputable section
namespace Kasumi.Impact.Inference
open Coupled Film Shot

variable {o : Shot} {B : Bench o} (d : Setup) (E : Study B) {I : Type} (p : I → o.Probe)

def score (f α β γ x y z : ℝ) := f + (α*x+β*y+γ*z)

theorem all_errors (f D r s α β γ u e : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∀ x y z, CoupledErrors D r s x y z → |u-score f α β γ x y z| ≤ e) ↔
      |u-(f+α*D)| ≤ e - margin r s α β γ := by
  constructor
  · intro h
    obtain ⟨x,hx,h₁⟩ := extremizer (α-β) r hr
    obtain ⟨y,hy,h₂⟩ := extremizer (β-γ) s hs
    have h₃ := (abs_le.mp (h (D+x) (y-x) (-y)
      (error_coordinates.mpr ⟨x,y,hx,hy,rfl,rfl,rfl⟩))).1
    have h₄ := (abs_le.mp (h (D+ -x) (-y- -x) (- -y)
      (error_coordinates.mpr ⟨-x,-y,by rwa [abs_neg],by rwa [abs_neg],rfl,rfl,rfl⟩))).2
    rw [abs_le,margin,←h₁,←h₂]
    unfold score at h₃ h₄
    constructor <;> linarith only [h₃,h₄]
  intro h x y z hh
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨hl,hu⟩ := abs_le.mp (weighted_error hh α β γ)
  rw [score,abs_le]
  constructor <;> linarith only [h₁,h₂,hl,hu]

def Robust (F : Target o) (D : Target o) (r s α β γ e : ℝ) :=
  ∃ policy : Capture → Policy I, ∀ a, ∀ ha : Fits o a, ∀ u,
    Outputs p a u (policy (record d (E.run ha))) → ∀ x y z, CoupledErrors (D a ha) r s x y z →
      |u - score (F a ha) α β γ x y z| ≤ e

def total (inc : ℝ) : Target o :=
  fun _ ha => inc - Solution.storage d (E.run ha)

theorem constant_total (inc : ℝ) : Direction (total d E inc) 0 := by
  intro a b ha hb
  obtain ⟨p,q,_⟩ := same_balance d E ha hb
  rw [total,total,←Solution.storage_change d (E.run ha) (E.valid ha),
    ←Solution.storage_change d (E.run hb) (E.valid hb),p,q,sub_self,zero_mul]

variable {F D : Target o} {q v r s : ℝ}

theorem minimax (hf : Direction F q) (hd : Direction D v) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (α β γ e : ℝ) :
    Robust d E p F D r s α β γ e ↔
      margin r s α β γ + |q+α*v| * o.radius ≤ e ∨
        ∃ i, margin r s α β γ + |q+α*v| * o.risk (p i) ≤ e := by
  let g : Target o := fun a ha => F a ha + α*D a ha
  have hg : Direction g (q+α*v) := by
    intro a b ha hb
    unfold g
    rw [add_sub_add_comm,←mul_sub,hf a b ha hb,hd a b ha hb]
    ring
  have hu : Robust d E p F D r s α β γ e ↔
      Resolved d E p g (e-margin r s α β γ) := by
    simp only [Robust,Resolved,all_errors _ _ _ _ _ _ _ _ _ hr hs,g]
  rw [hu,price d E p hg]
  simp only [le_sub_iff_add_le',add_comm (margin _ _ _ _ _)]

theorem combined {K : Type} [Fintype K] (m : K → Meter E) (inc : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (α β γ e : ℝ) :
    let F : Target o := fun _ h => ∑ i, value d E h (m i)
    let q := ∑ i, coefficient E (m i)
    Robust d E p F (total d E inc) r s α β γ e ↔
      margin r s α β γ + |q| * o.radius ≤ e ∨
        ∃ i, margin r s α β γ + |q| * o.risk (p i) ≤ e := by
  simpa only [mul_zero,add_zero] using
    minimax d E p (collection d E m) (constant_total d E inc) hr hs α β γ e

end Kasumi.Impact.Inference
#print axioms Kasumi.Impact.Inference.all_errors
#print axioms Kasumi.Impact.Inference.constant_total
#print axioms Kasumi.Impact.Inference.minimax
#print axioms Kasumi.Impact.Inference.combined
