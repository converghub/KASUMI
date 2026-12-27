import BuriedObserve
import Rectangle

/-! Scalar jets with a chain rule along every differentiable path in the plane. Only continuity of the two first derivatives at the observation times is required. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
abbrev Scalar := ℝ → ℝ → ℝ

def Regular (J : Set ℝ) (f : Scalar) :=
  ∀ t ∈ J, ∀ x, ContinuousAt (Function.uncurry f) (t,x)

structure Jet (J : Set ℝ) where
  val : Scalar
  dt : Scalar
  dx : Scalar
  cv : Regular J val
  ct : Regular J dt
  cx : Regular J dx
  chain : ∀ {a b : ℝ → ℝ} {s v w : ℝ}, a s ∈ J →
    HasDerivAt a v s → HasDerivAt b w s →
    HasDerivAt (fun z => val (a z) (b z)) (dt (a s) (b s)*v+dx (a s) (b s)*w) s

variable {J K : Set ℝ} {s t x : ℝ}

def con (c : ℝ) : Jet J :=
  ⟨fun _ _ => c,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => continuousAt_const,
   fun _ _ _ => continuousAt_const,fun _ _ _ => continuousAt_const,by
    intro a b z v w _ _ _
    simp only [zero_mul,zero_add]
    exact hasDerivAt_const _ _⟩

def clock : Jet J :=
  ⟨fun t _ => t,fun _ _ => 1,fun _ _ => 0,fun _ _ _ => continuous_fst.continuousAt,
   fun _ _ _ => continuousAt_const,fun _ _ _ => continuousAt_const,by
    intro a b z v w _ ha _
    simpa using ha⟩

def space : Jet J :=
  ⟨fun _ x => x,fun _ _ => 0,fun _ _ => 1,fun _ _ _ => continuous_snd.continuousAt,
   fun _ _ _ => continuousAt_const,fun _ _ _ => continuousAt_const,by
    intro a b z v w _ _ hb
    simpa using hb⟩

instance : Add (Jet J) where
  add f g := ⟨fun t x => f.val t x + g.val t x,fun t x => f.dt t x + g.dt t x,
    fun t x => f.dx t x + g.dx t x,
    fun t h x => (f.cv t h x).add (g.cv t h x),
    fun t h x => (f.ct t h x).add (g.ct t h x),
    fun t h x => (f.cx t h x).add (g.cx t h x),by
      intro a b z v w h ha hb
      convert (f.chain h ha hb).add (g.chain h ha hb) using 1
      ring⟩

instance : Sub (Jet J) where
  sub f g := ⟨fun t x => f.val t x - g.val t x,fun t x => f.dt t x - g.dt t x,
    fun t x => f.dx t x - g.dx t x,
    fun t h x => (f.cv t h x).sub (g.cv t h x),
    fun t h x => (f.ct t h x).sub (g.ct t h x),
    fun t h x => (f.cx t h x).sub (g.cx t h x),by
      intro a b z v w h ha hb
      convert (f.chain h ha hb).sub (g.chain h ha hb) using 1
      ring⟩

instance : Mul (Jet J) where
  mul f g := ⟨fun t x => f.val t x * g.val t x,
    fun t x => f.dt t x*g.val t x + f.val t x*g.dt t x,
    fun t x => f.dx t x*g.val t x + f.val t x*g.dx t x,
    fun t h x => (f.cv t h x).mul (g.cv t h x),
    fun t h x => ((f.ct t h x).mul (g.cv t h x)).add ((f.cv t h x).mul (g.ct t h x)),
    fun t h x => ((f.cx t h x).mul (g.cv t h x)).add ((f.cv t h x).mul (g.cx t h x)),by
      intro a b z v w h ha hb
      convert (f.chain h ha hb).mul (g.chain h ha hb) using 1
      ring⟩

theorem val_add (f g : Jet J) : (f+g).val t x = f.val t x+g.val t x := rfl
theorem val_sub (f g : Jet J) : (f-g).val t x = f.val t x-g.val t x := rfl
theorem val_mul (f g : Jet J) : (f*g).val t x = f.val t x*g.val t x := rfl
theorem val_const (c : ℝ) : (con c : Jet J).val t x = c := rfl
theorem dt_mul (f g : Jet J) :
    (f*g).dt t x = f.dt t x*g.val t x + f.val t x*g.dt t x := rfl
theorem dx_mul (f g : Jet J) :
    (f*g).dx t x = f.dx t x*g.val t x + f.val t x*g.dx t x := rfl

theorem along_t (f : Jet J) (h : t ∈ J) (x : ℝ) :
    HasDerivAt (fun z => f.val z x) (f.dt t x) t := by
  simpa using f.chain h (hasDerivAt_id' t) (hasDerivAt_const t x)

theorem along_x (f : Jet J) (h : t ∈ J) (x : ℝ) :
    HasDerivAt (f.val t) (f.dx t x) x := by
  simpa using f.chain h (hasDerivAt_const x t) (hasDerivAt_id' x)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.val_add
#print axioms Kasumi.BuriedWeak.val_sub
#print axioms Kasumi.BuriedWeak.val_mul
#print axioms Kasumi.BuriedWeak.val_const
#print axioms Kasumi.BuriedWeak.dt_mul
#print axioms Kasumi.BuriedWeak.dx_mul
#print axioms Kasumi.BuriedWeak.along_t
#print axioms Kasumi.BuriedWeak.along_x
