import ImpactGermScalar

/-! Changing the energy coordinate by a volume-dependent convex
combination. At fixed volume this preserves a positive entropy
derivative wherever the original derivative was positive. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Filter Set
open scoped Topology ContDiff

def Agrees (u v : Caloric) (τ s : ℝ) :=
  (fun p : ℝ × ℝ => v.U p.1 p.2) =ᶠ[𝓝 (τ,s)] (fun p => u.U p.1 p.2)

def Smooth (u : Caloric) :=
  ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u.U p.1 p.2) {p | 0 < p.1}

def Warm (u : Caloric) := ∀ τ s, 0 < τ → 0 < deriv (u.U τ) s

structure Preserves (u v : Caloric) : Prop where
  smooth : Smooth u → Smooth v
  thermal : ∀ τ s, 0 < deriv (u.U τ) s → 0 < deriv (v.U τ) s

theorem keeps_warm {u v : Caloric} (hp : Preserves u v) (hu : Warm u) : Warm v :=
  fun τ s h => hp.thermal τ s (hu τ s h)

def blend (t : ℝ) (f : ℝ → ℝ) (y : ℝ) := (1-t)*y + t*f y

variable {t : ℝ} {f : ℝ → ℝ} {u : Caloric} {w : ℝ → ℝ}

theorem blend_fixed (t : ℝ) {y : ℝ} (hy : f y = y) : blend t f y = y := by
  rw [blend,hy]
  ring

theorem convex_pos (ht : t ∈ Icc (0:ℝ) 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (1-t)*a + t*b := by
  rcases ht.1.eq_or_lt with h|h
  · simpa only [←h,sub_zero,one_mul,zero_mul,add_zero] using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos h hb)

theorem blend_increasing (ht : t ∈ Icc (0:ℝ) 1) (hf : StrictMono f) :
    StrictMono (blend t f) := by
  intro a b hab
  apply sub_pos.mp
  rw [blend,blend,show (1-t)*b + t*f b - ((1-t)*a + t*f a) =
      (1-t)*(b-a) + t*(f b-f a) by ring]
  exact convex_pos ht (sub_pos.mpr hab) (sub_pos.mpr (hf hab))

theorem blend_positive (ht : t ∈ Icc (0:ℝ) 1)
    (hs : ContDiff ℝ ∞ f) (hp : ∀ y, 0 < deriv f y) (y : ℝ) :
    0 < deriv (blend t f) y := by
  have h := ((hasDerivAt_id' y).const_mul (1-t)).add
    (((hs.differentiable (by simp) y).hasDerivAt).const_mul t)
  unfold blend
  rw [h.deriv]
  exact convex_pos ht zero_lt_one (hp y)

def changeEnergy (u : Caloric) (hf : StrictMono f) (hw : ∀ τ, w τ ∈ Icc (0:ℝ) 1) :
    Caloric where
  U := fun τ s => blend (w τ) f (u.U τ s)
  increases := fun τ hτ => (blend_increasing (hw τ) hf).comp (u.increases _ hτ)

theorem change_preserves (hf : StrictMono f) (hw : ∀ τ, w τ ∈ Icc (0:ℝ) 1)
    (hs : ContDiff ℝ ∞ f) (hp : ∀ y, 0 < deriv f y)
    (hc : Smooth u → ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => w q.1) p) :
    Preserves u (changeEnergy u hf hw) := by
  constructor
  · intro hu
    have ho : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    rw [Smooth,ho.contDiffOn_iff] at hu ⊢
    intro p hp'
    have hu' := hu hp'
    have hw' := hc (ho.contDiffOn_iff.mpr hu) p hp'
    exact ((contDiffAt_const.sub hw').mul hu').add (hw'.mul (hs.contDiffAt.comp p hu'))
  intro τ s hd
  have hu : DifferentiableAt ℝ (u.U τ) s :=
    by_contra fun hn => hd.ne' (deriv_zero_of_not_differentiableAt hn)
  have hc' : ContDiff ℝ ∞ (blend (w τ) f) :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hs)
  have hg := (hc'.differentiable (by simp) (u.U τ s)).hasDerivAt
  rw [show (changeEnergy u hf hw).U τ = blend (w τ) f ∘ u.U τ from rfl,
    (hg.comp s hu.hasDerivAt).deriv]
  exact mul_pos (blend_positive (hw τ) hs hp _) hd

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.keeps_warm
#print axioms Kasumi.Impact.Interface.Germ.blend_fixed
#print axioms Kasumi.Impact.Interface.Germ.convex_pos
#print axioms Kasumi.Impact.Interface.Germ.blend_increasing
#print axioms Kasumi.Impact.Interface.Germ.blend_positive
#print axioms Kasumi.Impact.Interface.Germ.change_preserves
