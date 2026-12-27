import Physics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
A planar shear wave traversing a moving shock in two-dimensional Euler flow.
The fields are independent of the tangential coordinate. Thus ∂y of every
flux is zero and the scalar vorticity is ∂x v. We exhibit both smooth-side
extensions, their conservation laws and their matching at x = D t. The
low-pressure side is on the left if j > 0 and on the right if j < 0.
No assertion about a curved shock or general y-dependent data is made.
-/
noncomputable section
namespace Kasumi.Passage
open Jump
variable {a b : Gas} {γ D : ℝ} {F : ℝ → ℝ}

def phase (u k x t : ℝ) := k * (x - u * t)

def field (a : Gas) (k : ℝ) (F : ℝ → ℝ) (x t : ℝ) : Gas :=
  {a with v := F (phase a.u k x t)}

/-- The time derivative of the density and the spatial derivative of
its flux both exist and sum to zero. -/
def Law (Q G : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  ∃ r : ℝ, HasDerivAt (Q x) (-r) t ∧ HasDerivAt (fun y => G y t) r x

/-- Conservative mass, normal momentum, tangential momentum and total energy. -/
def Euler (γ : ℝ) (U : ℝ → ℝ → Gas) (x t : ℝ) : Prop :=
  Law (fun y s => (U y s).ρ) (fun y s => (U y s).ρ * (U y s).u) x t ∧
  Law (fun y s => (U y s).ρ * (U y s).u)
      (fun y s => (U y s).ρ * (U y s).u^2 + (U y s).p) x t ∧
  Law (fun y s => (U y s).ρ * (U y s).v)
      (fun y s => (U y s).ρ * (U y s).v * (U y s).u) x t ∧
  Law (fun y s => (U y s).E γ)
      (fun y s => ((U y s).E γ + (U y s).p) * (U y s).u) x t

theorem dx (hF : Differentiable ℝ F) (a : Gas) (k x t : ℝ) :
    HasDerivAt (fun y => (field a k F y t).v)
      (deriv F (phase a.u k x t) * k) x := by
  have hx : HasDerivAt (fun y => phase a.u k y t) k x := by
    simpa [phase] using
      ((hasDerivAt_id' x).sub (hasDerivAt_const x (a.u * t))).const_mul k
  exact (hF _).hasDerivAt.comp x hx

theorem dt (hF : Differentiable ℝ F) (a : Gas) (k x t : ℝ) :
    HasDerivAt (fun s => (field a k F x s).v)
      (-(a.u * (deriv F (phase a.u k x t) * k))) t := by
  have ht : HasDerivAt (fun s => phase a.u k x s) (k * (-a.u)) t := by
    simpa [phase] using
      ((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul a.u)).const_mul k
  convert (hF _).hasDerivAt.comp t ht using 1
  ring

theorem interior (hF : Differentiable ℝ F) (γ : ℝ) (a : Gas) (k x t : ℝ) :
    Euler γ (field a k F) x t := by
  have hx := dx hF a k x t
  have ht := dt hF a k x t
  let q := deriv F (phase a.u k x t) * k
  refine ⟨⟨0,?_,?_⟩,⟨0,?_,?_⟩,⟨a.ρ * q * a.u,?_,?_⟩,
    ⟨a.ρ * (field a k F x t).v * q * a.u,?_,?_⟩⟩
  · rw [neg_zero]; exact hasDerivAt_const t a.ρ
  · exact hasDerivAt_const x (a.ρ * a.u)
  · rw [neg_zero]; exact hasDerivAt_const t (a.ρ * a.u)
  · exact hasDerivAt_const x (a.ρ * a.u^2 + a.p)
  · convert ht.const_mul a.ρ using 1
    unfold q
    ring
  · exact (hx.const_mul a.ρ).mul_const a.u
  · have he := ((((ht.pow 2).const_add (a.u^2)).const_mul a.ρ).div_const 2).const_add
      (a.p / (γ-1))
    convert he using 1
    unfold q
    ring
  · have he := ((((hx.pow 2).const_add (a.u^2)).const_mul a.ρ).div_const 2).const_add
      (a.p / (γ-1))
    convert (he.add_const a.p).mul_const a.u using 1
    unfold q
    ring

/-- Away from the shock the shear gives no entropy source, even if the
profile has large derivatives. -/
def Adiabatic (γ : ℝ) (U : ℝ → ℝ → Gas) (x t : ℝ) : Prop :=
  Law (fun y s => (U y s).ρ * (U y s).s γ)
      (fun y s => (U y s).ρ * (U y s).s γ * (U y s).u) x t

theorem advected (F : ℝ → ℝ) (γ : ℝ) (a : Gas) (k x t : ℝ) :
    Adiabatic γ (field a k F) x t := by
  refine ⟨0,?_,hasDerivAt_const x (a.ρ * a.s γ * a.u)⟩
  rw [neg_zero]
  exact hasDerivAt_const t (a.ρ * a.s γ)

theorem align (h : RH γ D a b) (t : ℝ) :
    phase b.u (b.ρ / a.ρ) (D*t) t = phase a.u 1 (D*t) t := by
  have hm := h.mass
  unfold Gas.j at hm
  have ha := a.density
  unfold phase
  field_simp
  linarith only [congrArg (fun z : ℝ => z * t) hm]

theorem front (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p)
    (F : ℝ → ℝ) (t : ℝ) :
    RH γ D (field a 1 F (D*t) t) (field b (b.ρ / a.ρ) F (D*t) t) := by
  refine Hugoniot.construct hg h.mass h.normal ?_ (Hugoniot.derive hg h hp).2.2.1
  simp only [field,align h]

def curl (U : ℝ → ℝ → Gas) (x t : ℝ) := deriv (fun y => (U y t).v) x

/-- Vorticity is evaluated from the two extensions at the crossing. -/
theorem vorticity (h : RH γ D a b) (hF : Differentiable ℝ F) (t : ℝ) :
    curl (field b (b.ρ / a.ρ) F) (D*t) t =
      (b.ρ / a.ρ) * curl (field a 1 F) (D*t) t := by
  unfold curl
  rw [(dx hF b _ _ _).deriv,(dx hF a _ _ _).deriv,align h]
  ring

theorem compression (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p) :
    1 < b.ρ / a.ρ := by
  have ht := (one_lt_div a.pressure).mpr hp
  have hγ : 0 < γ := by linarith only [hg]
  have h1 : 0 < γ - 1 := sub_pos.mpr hg
  have h2 := div_pos b.pressure a.pressure
  rw [(Hugoniot.derive hg h hp).2.2.1,ratio,lt_div_iff₀ (by positivity)]
  linarith only [ht]

theorem amplified (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p)
    (hF : Differentiable ℝ F) (t : ℝ) (hn : curl (field a 1 F) (D*t) t ≠ 0) :
    |curl (field a 1 F) (D*t) t| < |curl (field b (b.ρ / a.ρ) F) (D*t) t| := by
  rw [vorticity h hF,abs_mul,abs_of_pos (div_pos b.density a.density)]
  exact lt_mul_of_one_lt_left (abs_pos.mpr hn) (compression hg h hp)

/-- Any prescribed upstream vorticity can coexist with exactly the same
pair of shock traces at a chosen time. -/
theorem realize (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p) (t w : ℝ) :
    ∃ F : ℝ → ℝ, Differentiable ℝ F ∧
      field a 1 F (D*t) t = a ∧ field b (b.ρ / a.ρ) F (D*t) t = b ∧
      curl (field a 1 F) (D*t) t = w ∧
      curl (field b (b.ρ / a.ρ) F) (D*t) t = (b.ρ / a.ρ) * w := by
  let z₀ := phase a.u 1 (D*t) t
  let F := fun z : ℝ => a.v + w * (z - z₀)
  have hd (z : ℝ) : HasDerivAt F w z := by
    simpa [F] using (((hasDerivAt_id' z).sub (hasDerivAt_const z z₀)).const_mul w).const_add a.v
  have hF : Differentiable ℝ F := fun z => (hd z).differentiableAt
  have hc : curl (field a 1 F) (D*t) t = w := by
    rw [curl,(dx hF a _ _ _).deriv,(hd _).deriv,mul_one]
  refine ⟨F,hF,?_,?_,hc,by rw [vorticity h hF,hc]⟩
  · simp only [field,F,z₀,sub_self,mul_zero,add_zero]
  · simp only [field,F,z₀,align h,sub_self,mul_zero,add_zero,(Hugoniot.derive hg h hp).2.1]

/-- The wave can change the kinetic energy and the vorticity, while the
entropy increment and mass-weighted production agree with the base shock. -/
theorem solution (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p)
    (hF : Differentiable ℝ F) (t : ℝ) :
    let A := field a 1 F
    let B := field b (b.ρ / a.ρ) F
    (∀ x, Euler γ A x t ∧ Euler γ B x t) ∧
    (∀ x, Adiabatic γ A x t ∧ Adiabatic γ B x t) ∧
    RH γ D (A (D*t) t) (B (D*t) t) ∧
    curl B (D*t) t = (b.ρ / a.ρ) * curl A (D*t) t ∧
    (B (D*t) t).s γ - (A (D*t) t).s γ = b.s γ - a.s γ ∧
    (B (D*t) t).s γ - (A (D*t) t).s γ = entropy γ (press γ (a.mn2 γ D)) ∧
    0 < |(A (D*t) t).j D| * ((B (D*t) t).s γ - (A (D*t) t).s γ) := by
  have hs := Physics.exact hg h hp
  exact ⟨fun x => ⟨interior hF γ a 1 x t,interior hF γ b _ x t⟩,
    fun x => ⟨advected F γ a 1 x t,advected F γ b _ x t⟩,
    front hg h hp F t,vorticity h hF t,rfl,hs⟩

end Kasumi.Passage
#print axioms Kasumi.Passage.dx
#print axioms Kasumi.Passage.dt
#print axioms Kasumi.Passage.interior
#print axioms Kasumi.Passage.advected
#print axioms Kasumi.Passage.align
#print axioms Kasumi.Passage.front
#print axioms Kasumi.Passage.vorticity
#print axioms Kasumi.Passage.compression
#print axioms Kasumi.Passage.amplified
#print axioms Kasumi.Passage.realize
#print axioms Kasumi.Passage.solution
