import ImpactDesign

/-! Decision trees over an arbitrary catalogue of pressure probes. Real
readings can control every later decision. Every branch terminates but
there need be no common bound on depth or number of possible readings. -/
noncomputable section
namespace Kasumi.Impact.Shot
open Set

variable {o : Shot} {I : Type}

inductive Policy (I : Type)
  | report (value : ℝ)
  | measure (index : I) (next : ℝ → Policy I)

def Outputs (p : I → o.Probe) (a : Fluid) (u : ℝ) : Policy I → Prop
  | .report x => u = x
  | .measure i next => ∃ k, |k-a.K (p i).rise| ≤ (p i).error ∧ Outputs p a u (next k)

def Guarantees (p : I → o.Probe) (D : Policy I) (e : ℝ) :=
  ∀ a, Fits o a → ∀ u, Outputs p a u D → |u - a.heat o.d| ≤ e

def single (p : I → o.Probe) (i : I) : Policy I :=
  .measure i (fun k => .report (o.estimate (p i) k))

variable (p : I → o.Probe)

theorem terminates (D : Policy I) (a : Fluid) : ∃ u, Outputs p a u D := by
  induction D with
  | report x => exact ⟨x,rfl⟩
  | measure i next ih =>
    obtain ⟨u,hu⟩ := ih (a.K (p i).rise)
    exact ⟨u,_,by simpa using (p i).nonneg,hu⟩

theorem common_reply (D : Policy I) {a b : Fluid} (ha : Fits o a) (hb : Fits o b)
    (h : ∀ i, |b.g.γ-a.g.γ| ≤ 2*o.noise (p i)) :
    ∃ u, Outputs p a u D ∧ Outputs p b u D := by
  induction D with
  | report x => exact ⟨x,rfl,rfl⟩
  | measure i next ih =>
    obtain ⟨l,r⟩ := indistinguishable (p i) ha hb (h i)
    obtain ⟨u,hu,hv⟩ := ih ((a.K (p i).rise + b.K (p i).rise)/2)
    exact ⟨u,⟨_,l,hu⟩,_,r,hv⟩

theorem single_guarantee (i : I) : Guarantees p (single p i) (o.risk (p i)) := by
  intro a ha u hu
  obtain ⟨k,hk,rfl⟩ := hu
  exact (coverage (p i) ha hk).1.trans (coverage (p i) ha hk).2

theorem lower_bound {w : ℝ} (hw : 0 ≤ w) (h : ∀ i, w ≤ 2 * o.noise (p i))
    {D : Policy I} {e : ℝ} (he : Guarantees p D e) : o.breadth w / 2 ≤ e := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),←o.exact_resolution hw]
  intro x hx y hy hxy
  obtain ⟨u,h₁,h₂⟩ := common_reply p D (fits hx) (fits hy) (fun i => hxy.trans (h i))
  have bx := he _ (fits hx) u h₁
  have by' := he _ (fits hy) u h₂
  rw [(fits hx).heat,abs_le] at bx
  rw [(fits hy).heat,abs_le] at by'
  change -e ≤ u-o.loss x ∧ u-o.loss x ≤ e at bx
  change -e ≤ u-o.loss y ∧ u-o.loss y ≤ e at by'
  rw [abs_le]
  constructor <;> linarith only [bx.1,bx.2,by'.1,by'.2]

theorem policy_minimax (i : I) (h : ∀ j, o.noise (p i) ≤ o.noise (p j)) :
    IsLeast {e | ∃ D, Guarantees p D e} (o.risk (p i)) := by
  refine ⟨⟨_,single_guarantee p i⟩,?_⟩
  rintro e ⟨D,he⟩
  exact lower_bound p (mul_nonneg (by norm_num) (noise_nn (p i)))
    (fun j => mul_le_mul_of_nonneg_left (h j) (by norm_num)) he

theorem no_gain (h : ∀ i, o.G - 1 ≤ 2*o.noise (p i)) :
    IsLeast {e | ∃ D, Guarantees p D e} o.radius := by
  constructor
  · refine ⟨.report o.center,fun a ha u hu => ?_⟩
    change u = o.center at hu
    rw [hu]
    exact o.minimax.1 a ha
  rintro e ⟨D,he⟩
  have m := lower_bound p (sub_nonneg.mpr o.G_gt.le) h he
  rw [o.saturation le_rfl] at m
  linarith only [m]

end Kasumi.Impact.Shot
#print axioms Kasumi.Impact.Shot.terminates
#print axioms Kasumi.Impact.Shot.common_reply
#print axioms Kasumi.Impact.Shot.single_guarantee
#print axioms Kasumi.Impact.Shot.lower_bound
#print axioms Kasumi.Impact.Shot.policy_minimax
#print axioms Kasumi.Impact.Shot.no_gain
