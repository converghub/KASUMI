import shear_data

/-! A classical transmission problem in the two bounded material layers.
The C¹ extensions outside the closed slabs only define endpoint derivatives.
The outer faces carry no tangential traction. -/
noncomputable section
namespace Kasumi.Antiplane
open Set

def dt (v : Field) (t X : ℝ) := deriv (fun s => v s X) t
def dx (v : Field) (t X : ℝ) := deriv (v t) X
def Cts (v : Field) := Continuous (Function.uncurry v)

structure Regular (v : Field) : Prop where
  cont : Cts v
  ct : Cts (dt v)
  cx : Cts (dx v)
  time : ∀ t X, HasDerivAt (fun s => v s X) (dt v t X) t
  space : ∀ t X, HasDerivAt (v t) (dx v t X) X

structure Layer (ρ G l r : ℝ) (v τ : Field) : Prop where
  vel : Regular v
  stress : Regular τ
  force : ∀ t ∈ Icc (0:ℝ) 1, ∀ X ∈ Icc l r,
    ρ*(dt v t X + damping t*v t X) = dx τ t X
  strain : ∀ t ∈ Icc (0:ℝ) 1, ∀ X ∈ Icc l r,
    dt τ t X + damping t*τ t X = G*dx v t X

structure State where
  u : Field
  q : Field
  v : Field
  σ : Field

def wave (p : ℝ) (f : ℝ → ℝ) : State := ⟨vf p f,tf p f,vs p f,ts p f⟩

structure Model (p : ℝ) (s : State) : Prop where
  water : Layer 4 (1/4) (-0.5) 0 s.u s.q
  solid : Layer 2 2 0 1 s.v s.σ
  load : ∀ t ∈ Icc (0:ℝ) 1, s.q t (-0.5) = 0 ∧ s.σ t 1 = 0
  coupling : ∀ t ∈ Icc (0:ℝ) 1, s.q t 0 = s.σ t 0 ∧ s.q t 0 = -p*(s.u t 0-s.v t 0)

def Starts (f : ℝ → ℝ) (s : State) :=
  (∀ X ∈ Icc (-0.5:ℝ) 0, s.u 0 X = initial f X ∧ s.q 0 X = 0) ∧
  ∀ X ∈ Icc (0:ℝ) 1, s.v 0 X = 0 ∧ s.σ 0 X = 0

def Same (a b : State) :=
  ∀ t ∈ Icc (0:ℝ) 1,
    (∀ X ∈ Icc (-0.5:ℝ) 0, a.u t X = b.u t X ∧ a.q t X = b.q t X) ∧
    ∀ X ∈ Icc (0:ℝ) 1, a.v t X = b.v t X ∧ a.σ t X = b.σ t X

theorem regular_of {v vt vx : Field} (hc : Cts v) (ht : Cts vt) (hx : Cts vx)
    (h : ∀ t X, HasDerivAt (fun s => v s X) (vt t X) t)
    (k : ∀ t X, HasDerivAt (v t) (vx t X) X) : Regular v := by
  have he : dt v = vt := funext fun t => funext fun X => (h t X).deriv
  have hf : dx v = vx := funext fun t => funext fun X => (k t X).deriv
  exact ⟨hc,he.symm ▸ ht,hf.symm ▸ hx,by rw [he]; exact h,by rw [hf]; exact k⟩

theorem regular_sub {u v : Field} (hu : Regular u) (hv : Regular v) : Regular (u-v) :=
  regular_of (vt := dt u-dt v) (vx := dx u-dx v)
    (Continuous.sub hu.cont hv.cont) (Continuous.sub hu.ct hv.ct) (Continuous.sub hu.cx hv.cx)
    (fun t X => (hu.time t X).sub (hv.time t X))
    (fun t X => (hu.space t X).sub (hv.space t X))

theorem rates_sub {u v : Field} (hu : Regular u) (hv : Regular v) (t X : ℝ) :
    dt (u-v) t X = dt u t X - dt v t X ∧ dx (u-v) t X = dx u t X - dx v t X :=
  ⟨((hu.time t X).sub (hv.time t X)).deriv,((hu.space t X).sub (hv.space t X)).deriv⟩

theorem layer_sub {ρ G l r : ℝ} {u v q σ : Field}
    (ha : Layer ρ G l r u q) (hb : Layer ρ G l r v σ) :
    Layer ρ G l r (u-v) (q-σ) := by
  refine ⟨regular_sub ha.vel hb.vel,regular_sub ha.stress hb.stress,?_,?_⟩
  · intro t ht X hx
    rw [(rates_sub ha.vel hb.vel t X).1,(rates_sub ha.stress hb.stress t X).2]
    simp only [Pi.sub_apply]
    linear_combination ha.force t ht X hx - hb.force t ht X hx
  · intro t ht X hx
    rw [(rates_sub ha.stress hb.stress t X).1,(rates_sub ha.vel hb.vel t X).2]
    simp only [Pi.sub_apply]
    linear_combination ha.strain t ht X hx - hb.strain t ht X hx

def diffState (a b : State) : State := ⟨a.u-b.u,a.q-b.q,a.v-b.v,a.σ-b.σ⟩

theorem model_sub {p : ℝ} {a b : State} (ha : Model p a) (hb : Model p b) :
    Model p (diffState a b) := by
  refine ⟨layer_sub ha.water hb.water,layer_sub ha.solid hb.solid,?_,?_⟩
  · intro t ht
    simp [diffState,(ha.load t ht).1,(ha.load t ht).2,(hb.load t ht).1,(hb.load t ht).2]
  · intro t ht
    obtain ⟨h₁,h₂⟩ := ha.coupling t ht
    obtain ⟨h₃,h₄⟩ := hb.coupling t ht
    simp only [diffState,Pi.sub_apply]
    exact ⟨by rw [h₁,h₃],by rw [h₂,h₄]; ring⟩

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.regular_of
#print axioms Kasumi.Antiplane.regular_sub
#print axioms Kasumi.Antiplane.rates_sub
#print axioms Kasumi.Antiplane.layer_sub
#print axioms Kasumi.Antiplane.model_sub
