import BuriedWeakJet

noncomputable section
namespace Kasumi.BuriedWeak
open Set
variable {J K : Set ℝ} {s t x : ℝ}

theorem pull_reg (h : J ⊆ K) (g : Jet J) {f : Scalar} (hf : Regular K f) :
    Regular J (fun t x => f t (g.val t x)) := by
  intro t ht x
  exact (hf t (h ht) _).comp (f:=fun z : ℝ×ℝ => (z.1,g.val z.1 z.2)) (x:=(t,x))
    (continuous_fst.continuousAt.prodMk (g.cv t ht x))

def pull (h : J ⊆ K) (f : Jet K) (g : Jet J) : Jet J where
  val t x := f.val t (g.val t x)
  dt t x := f.dt t (g.val t x) + f.dx t (g.val t x)*g.dt t x
  dx t x := f.dx t (g.val t x)*g.dx t x
  cv := pull_reg h g f.cv
  ct t ht x := (pull_reg h g f.ct t ht x).add
    ((pull_reg h g f.cx t ht x).mul (g.ct t ht x))
  cx t ht x := (pull_reg h g f.cx t ht x).mul (g.cx t ht x)
  chain := by
    intro a b z v w hz ha hb
    convert f.chain (h hz) ha (g.chain hz ha hb) using 1
    ring

def timeOnly (f f' : ℝ → ℝ) (h : ∀ t ∈ J, HasDerivAt f (f' t) t)
    (h' : ∀ t ∈ J, ContinuousAt f' t) : Jet J where
  val t _ := f t
  dt t _ := f' t
  dx _ _ := 0
  cv t ht _ := (h t ht).continuousAt.comp continuous_fst.continuousAt
  ct t ht _ := (h' t ht).comp continuous_fst.continuousAt
  cx _ _ _ := continuousAt_const
  chain := by
    intro a b z v w hz ha _
    rw [zero_mul,add_zero]
    exact (h _ hz).comp z ha

theorem pull_val (h : J ⊆ K) (f : Jet K) (g : Jet J) :
    (pull h f g).val t x = f.val t (g.val t x) := rfl
theorem pull_dt (h : J ⊆ K) (f : Jet K) (g : Jet J) :
    (pull h f g).dt t x = f.dt t (g.val t x)+f.dx t (g.val t x)*g.dt t x := rfl
theorem pull_dx (h : J ⊆ K) (f : Jet K) (g : Jet J) :
    (pull h f g).dx t x = f.dx t (g.val t x)*g.dx t x := rfl
theorem dt_add (f g : Jet J) :
    (f+g).dt t x = f.dt t x + g.dt t x := rfl
theorem dx_add (f g : Jet J) :
    (f+g).dx t x = f.dx t x + g.dx t x := rfl
theorem dt_sub (f g : Jet J) :
    (f-g).dt t x = f.dt t x - g.dt t x := rfl
theorem dx_sub (f g : Jet J) :
    (f-g).dx t x = f.dx t x - g.dx t x := rfl

theorem horizontal {f : Scalar} (hf : Regular J f) (ht : t ∈ J) : Continuous (f t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (hf t ht x).comp ((continuous_const (y:=t)).continuousAt.prodMk continuousAt_id)

theorem box {f : Scalar} {u l r : ℝ} (hf : Regular J f) (h : Icc s u ⊆ J) :
    ContinuousOn (Function.uncurry f) (Icc s u ×ˢ Icc l r) :=
  fun _ hq => (hf _ (h hq.1) _).continuousWithinAt

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.pull_reg
#print axioms Kasumi.BuriedWeak.pull_val
#print axioms Kasumi.BuriedWeak.pull_dt
#print axioms Kasumi.BuriedWeak.pull_dx
#print axioms Kasumi.BuriedWeak.dt_add
#print axioms Kasumi.BuriedWeak.dx_add
#print axioms Kasumi.BuriedWeak.dt_sub
#print axioms Kasumi.BuriedWeak.dx_sub
#print axioms Kasumi.BuriedWeak.horizontal
#print axioms Kasumi.BuriedWeak.box
