import reaction_feedback

/-!
Thermal feedback bounds for the exact trajectory.  The lower and upper
temperature vectors determine two different damping operators.  The
row speed box may straddle zero or the inlet threshold.  This treats
all four types of dissipative rows and the shock contribution, without
mixing reversible work or a residual into a physical heat channel.
-/
noncomputable section
namespace Kasumi.Reaction.Coupling
open Set Finset

variable {I R C : Type} [Fintype C] (a : Coupling I R C)
    {lo θ hi : C → ℝ} {z δ : R → ℝ}

def shockLower (z δ : R → ℝ) (j : R) := (a.g.law j).shock (z j + δ j)
def shockUpper (z δ : R → ℝ) (j : R) := (a.g.law j).shock (z j - δ j)

def viscLower (lo : C → ℝ) (z δ : R → ℝ) (j : R) :=
  ((a.hot lo).law j).d * (max (|z j| - δ j) 0)^2

def viscUpper (hi : C → ℝ) (z δ : R → ℝ) (j : R) :=
  ((a.hot hi).law j).d * (|z j| + δ j)^2

theorem row_interval (hl : lo ≤ θ) (hu : θ ≤ hi) (j : R) {y : ℝ}
    (hy : |y-z j| ≤ δ j) :
    ((a.hot θ).law j).shock y ∈ Icc (a.shockLower z δ j) (a.shockUpper z δ j) ∧
    ((a.hot θ).law j).visc y ∈ Icc (a.viscLower lo z δ j) (a.viscUpper hi z δ j) := by
  have hv := ((a.hot θ).law j).visc_interval hy
  exact ⟨(a.g.law j).shock_interval hy,
    (mul_le_mul_of_nonneg_right (a.damping_mono hl j) (sq_nonneg _)).trans hv.1,
    hv.2.trans (mul_le_mul_of_nonneg_right (a.damping_mono hu j) (sq_nonneg _))⟩

/-- The five channels are indexed by none for the shock and some k
for each of drag, fluid, solid and slip. -/
def pick (k : Option Channel) (f g : R → ℝ) (j : R) : ℝ :=
  match k with
  | none => f j
  | some b => if (a.g.law j).kind = b then g j else 0

theorem pick_mono (k : Option Channel) {f g p q : R → ℝ} (hf : f ≤ p) (hg : g ≤ q) :
    a.pick k f g ≤ a.pick k p q := by
  intro j
  cases k with
  | none => exact hf j
  | some b =>
    simp only [pick]
    split
    · exact hg j
    · exact le_rfl

def channelLower (k : Option Channel) (lo : C → ℝ) (z δ : R → ℝ) :=
  a.pick k (a.shockLower z δ) (a.viscLower lo z δ)

def channelUpper (k : Option Channel) (hi : C → ℝ) (z δ : R → ℝ) :=
  a.pick k (a.shockUpper z δ) (a.viscUpper hi z δ)

variable [Fintype R]

def scatter (f : R → ℝ) (c : C) := ∑ j, a.share c j * f j

theorem scatter_mono {f g : R → ℝ} (h : f ≤ g) : a.scatter f ≤ a.scatter g :=
  fun c => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (a.weights c j)

theorem scatter_sum (f : R → ℝ) : ∑ c, a.scatter f c = ∑ j, f j := by
  unfold scatter
  rw [sum_comm]
  simp only [← sum_mul,a.partition,one_mul]

def stepLower (h : ℝ) (lo : C → ℝ) (z δ : R → ℝ) :=
  lo + h • a.scatter (a.shockLower z δ + a.viscLower lo z δ)

def stepUpper (h : ℝ) (hi : C → ℝ) (z δ : R → ℝ) :=
  hi + h • a.scatter (a.shockUpper z δ + a.viscUpper hi z δ)

variable [Fintype I] {h : ℝ} {s : State I C} {w : I → ℝ}

def channelRows (k : Option Channel) (θ : C → ℝ) (w : I → ℝ) :=
  a.pick k (fun j => ((a.hot θ).law j).shock (a.g.applyB w j))
    (fun j => ((a.hot θ).law j).visc (a.g.applyB w j))

def channelRate (k : Option Channel) (θ : C → ℝ) (w : I → ℝ) : ℝ :=
  match k with
  | none => (a.hot θ).shockRate w
  | some b => (a.hot θ).rate b w

theorem channel_sum (k : Option Channel) (θ : C → ℝ) (w : I → ℝ) :
    (∑ j, a.channelRows k θ w j) = a.channelRate k θ w := by
  cases k <;> rfl

theorem channel_scatter (k : Option Channel) (θ : C → ℝ) (w : I → ℝ) :
    (∑ c, a.scatter (a.channelRows k θ w) c) = a.channelRate k θ w := by
  rw [scatter_sum,channel_sum]

omit [Fintype R] in
theorem channel_rows_interval (k : Option Channel) (hl : lo ≤ θ) (hu : θ ≤ hi)
    (hw : ∀ j, |a.g.applyB w j - z j| ≤ δ j) :
    a.channelLower k lo z δ ≤ a.channelRows k θ w ∧
    a.channelRows k θ w ≤ a.channelUpper k hi z δ := by
  have e (j : R) := a.row_interval hl hu j (hw j)
  exact ⟨a.pick_mono k (fun j => (e j).1.1) (fun j => (e j).2.1),
    a.pick_mono k (fun j => (e j).1.2) (fun j => (e j).2.2)⟩

theorem channel_interval (k : Option Channel) (hl : lo ≤ θ) (hu : θ ≤ hi)
    (hw : ∀ j, |a.g.applyB w j - z j| ≤ δ j) :
    a.channelRate k θ w ∈ Icc (∑ j, a.channelLower k lo z δ j)
      (∑ j, a.channelUpper k hi z δ j) ∧
    a.scatter (a.channelLower k lo z δ) ≤ a.scatter (a.channelRows k θ w) ∧
    a.scatter (a.channelRows k θ w) ≤ a.scatter (a.channelUpper k hi z δ) := by
  obtain ⟨ha,hb⟩ := a.channel_rows_interval k hl hu hw
  rw [← channel_sum]
  exact ⟨⟨sum_le_sum fun j _ => ha j,sum_le_sum fun j _ => hb j⟩,
    a.scatter_mono ha,a.scatter_mono hb⟩

theorem step_interval (hh : 0 ≤ h) (hl : lo ≤ s.temp) (hu : s.temp ≤ hi)
    (hw : ∀ j, |a.g.applyB w j - z j| ≤ δ j) :
    a.stepLower h lo z δ ≤ (a.stepAt h s w).temp ∧
      (a.stepAt h s w).temp ≤ a.stepUpper h hi z δ := by
  have e (j : R) := a.row_interval hl hu j (hw j)
  constructor
  · intro c
    exact add_le_add (hl c) (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (add_le_add (e j).1.1 (e j).2.1) (a.weights c j)) hh)
  · intro c
    exact add_le_add (hu c) (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (add_le_add (e j).1.2 (e j).2.2) (a.weights c j)) hh)

/-- The five scattered rates recover exactly the source driving the
next step. This identity holds cell by cell, before any spatial sum. -/
theorem channel_source (θ : C → ℝ) (w : I → ℝ) (c : C) :
    let r := fun k => a.scatter (a.channelRows k θ w) c
    a.source θ w c = r none + r (some .drag) + r (some .fluid) +
      r (some .solid) + r (some .slip) := by
  simp only [source,scatter,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  cases hkind : (a.g.law j).kind <;> simp [channelRows,pick,hkind,mul_add]

/-- Enclose one chosen channel over all preceding steps.  A single
choice of the channel is used throughout the sum. -/
theorem cumulative_interval {θ lo hi : ℕ → C → ℝ} {w : ℕ → I → ℝ} {z δ : ℕ → R → ℝ}
    (hh : 0 ≤ h) (k : Option Channel) (n : ℕ)
    (hl : ∀ m < n, lo m ≤ θ m) (hu : ∀ m < n, θ m ≤ hi m)
    (hw : ∀ m < n, ∀ j, |a.g.applyB (w m) j - z m j| ≤ δ m j) :
    (∑ m ∈ range n, h * a.channelRate k (θ m) (w m)) ∈ Icc
      (∑ m ∈ range n, h * ∑ j, a.channelLower k (lo m) (z m) (δ m) j)
      (∑ m ∈ range n, h * ∑ j, a.channelUpper k (hi m) (z m) (δ m) j) := by
  have e (m : ℕ) (hm : m ∈ range n) :=
    (a.channel_interval k (hl m (mem_range.mp hm)) (hu m (mem_range.mp hm))
      (hw m (mem_range.mp hm))).1
  exact ⟨sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (e m hm).1 hh,
    sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (e m hm).2 hh⟩

end Kasumi.Reaction.Coupling
end
#print axioms Kasumi.Reaction.Coupling.row_interval
#print axioms Kasumi.Reaction.Coupling.pick_mono
#print axioms Kasumi.Reaction.Coupling.scatter_mono
#print axioms Kasumi.Reaction.Coupling.scatter_sum
#print axioms Kasumi.Reaction.Coupling.channel_sum
#print axioms Kasumi.Reaction.Coupling.channel_scatter
#print axioms Kasumi.Reaction.Coupling.channel_rows_interval
#print axioms Kasumi.Reaction.Coupling.channel_interval
#print axioms Kasumi.Reaction.Coupling.step_interval
#print axioms Kasumi.Reaction.Coupling.channel_source
#print axioms Kasumi.Reaction.Coupling.cumulative_interval
