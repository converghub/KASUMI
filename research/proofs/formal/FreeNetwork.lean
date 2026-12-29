import FreeRecovery
import ThermalMain

/-! A single predictor for arbitrary finite networks. A known upper
bound on the initial kinetic energy is normalized to one. Unused
energy may be treated as a zero-rate mode. -/
noncomputable section
namespace Kasumi.Thermal.Free
open PhaseAffine PhaseDrag Finset MeasureTheory
open StiffPhase (EOS)

variable {J P V : Type*} [Fintype J] {t ε y : J → ℝ} {T a r : ℝ} {b : J → ℝ}

/-- The unknown rate may be arbitrarily large. -/
def Covers (t ε : J → ℝ) (T r a : ℝ) (b : J → ℝ) :=
  ∀ l : ℝ, 0 ≤ l →
    |response l T - (a + ∑ j, b j * response l (t j))| + (∑ j, |b j| * ε j) ≤ r

def Uniform (t ε : J → ℝ) (T r : ℝ) := ∃ a b, Covers t ε T r a b

theorem include_zero (h : ∀ l : ℝ, 0 < l →
    |response l T - (a + ∑ j, b j * response l (t j))| + (∑ j, |b j| * ε j) ≤ r) :
    Covers t ε T r a b := by
  let S := {l : ℝ | |response l T - (a + ∑ j, b j * response l (t j))| +
    (∑ j, |b j| * ε j) ≤ r}
  have hc : IsClosed S := isClosed_le (by unfold response; fun_prop) continuous_const
  have hs : closure (Set.Ioi (0 : ℝ)) ⊆ S := closure_minimal (fun l hl => h l hl) hc
  rw [closure_Ioi] at hs
  exact fun _ hl => hs hl

theorem all_laws (he : ∀ j, 0 ≤ ε j) (hr : 0 ≤ r) :
    (∃ R, Predict (fun j (l : Set.Ioi (0 : ℝ)) => response l (t j)) ε
      (fun l => response l T) r R) ↔ Uniform t ε T r := by
  rw [minimax he hr]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,include_zero fun l hl => h ⟨l,hl⟩⟩
  rintro ⟨a,b,h⟩
  exact ⟨a,b,fun l => h _ (le_of_lt l.property)⟩

/-- A finite optimum exists at arbitrary nonnegative times. -/
theorem optimal (he : ∀ j, 0 ≤ ε j) (hT : 0 ≤ T) :
    ∃ r, 0 ≤ r ∧ Uniform t ε T r ∧ ∀ s, 0 ≤ s → Uniform t ε T s → r ≤ s := by
  let X := Set.Ici (0:ℝ)
  let A := fun j (l : X) => response l (t j)
  let f := fun l : X => response l T
  have hv (l : X) : |f l| ≤ 1 := by
    have hl : 0 ≤ l.val := l.property
    have hn : -2*l.val*T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hl) hT
    unfold f
    rw [response,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hn))]
    exact sub_le_self _ (Real.exp_pos _).le
  obtain ⟨r,hr,⟨a,b,h⟩,hm⟩ := bounded (A:=A) he zero_le_one hv
  refine ⟨r,hr,⟨a,b,fun l hl => h ⟨l,hl⟩⟩,?_⟩
  rintro s hs ⟨c,d,hd⟩
  exact hm s hs ⟨c,d,fun l => hd _ l.property⟩

/-- A bound on the total mass of the spectrum is enough. -/
theorem subprobability [Fintype P] {L p : P → ℝ}
    (h : Covers t ε T r a b) (hl : ∀ i, 0 ≤ L i) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i ≤ 1) (hy : ∀ j, |y j - signal L p (t j)| ≤ ε j) :
    |signal L p T - (a + dot b y)| ≤ r := by
  let w := fun i : Option P => i.elim (1 - ∑ k, p k) p
  let u := fun i : Option P => i.elim 0 L
  have hw : Prob w := by
    constructor
    · rintro (_|i)
      · exact sub_nonneg.mpr hs
      · exact hp i
    simp [w,Fintype.sum_option]
  have hu : ∀ i, 0 ≤ u i := by
    rintro (_|i)
    · exact le_rfl
    · exact hl i
  have he (s : ℝ) : signal u w s = signal L p s := by
    simp [signal,dot,u,w,Fintype.sum_option,response]
  rw [←he]
  apply from_affine (A:=samples u t) (fun i => h (u i) (hu i))
  refine ⟨hw, fun j => ?_⟩
  change |y j - signal u w (t j)| ≤ ε j
  rw [he]
  exact hy j

variable [Fintype P] {k : P → P → ℝ}

/-- Arbitrary numbers of phases and velocity components. No graph or
mass data enter the predictor. -/
theorem network [Fintype V] {m : P → ℝ} {v : ℝ → P → V → ℝ}
    (h : Covers t ε T r a b) (ht : ∀ j, 0 ≤ t j) (hT : 0 ≤ T)
    (hk : Law k) (hm : ∀ i, 0 < m i) (hv : Operator.MassFlow k m v)
    (hb : PhaseODE.kinetic m (v 0) ≤ 1)
    (hy : ∀ j, |y j - ∫ s in (0:ℝ)..t j, ∑ i, heat (v s) k i| ≤ ε j) :
    |(∫ s in (0:ℝ)..T, ∑ i, heat (v s) k i) - (a + dot b y)| ≤ r := by
  obtain ⟨L,hl,hv'⟩ := Operator.mass_spectral hk hm
  obtain ⟨p,hp,hp',hs⟩ := hv' v hv
  rw [hs T hT]
  exact subprobability h hl hp (hp'.trans_le hb) (fun j => by rw [←hs _ (ht j)]; exact hy j)

/-- No prescribed modal subspace or graph in the Euler upper bound. -/
theorem shear {g : P → EOS} {u : Fluid P} {z : ℝ → P → ℝ} {B : ℝ}
    (h : Covers t ε T r a b) (ht : ∀ j, 0 ≤ t j) (hT : 0 ≤ T)
    (hk : Law k) (hu : PDE g k u) (hl : Layout B z u) (hb : transverse (z 0) ≤ 1)
    (x : Continuum.X) (hy : ∀ j, |y j - cumulative k u x (t j)| ≤ ε j) :
    |cumulative k u x T - (a + dot b y)| ≤ r := by
  have hz := forced hu hl
  let v := fun s i (_ : Unit) => z s i
  have hv : Operator.Flow k v := fun s hs i _ => hz s hs i
  have hs (s) : Operator.kinetic (v s) = transverse (z s) := by
    simp [Operator.kinetic,v,PhaseDrag.sq,transverse,sum_div]
  obtain ⟨L,hL,hs'⟩ := Operator.spectral hk (A:=Unit)
  obtain ⟨p,hp,hw,he⟩ := hs' v hv
  have hd (s) (h₁ : 0 ≤ s) : cumulative k u x s = signal L p s := by
    rw [drops hk hl hz x h₁,← he s h₁,hs,hs]
  rw [hs] at hw
  rw [hd T hT]
  exact subprobability h hL hp (hw.trans_le hb) (fun j => by rw [←hd _ (ht j)]; exact hy j)

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.include_zero
#print axioms Kasumi.Thermal.Free.all_laws
#print axioms Kasumi.Thermal.Free.optimal
#print axioms Kasumi.Thermal.Free.subprobability
#print axioms Kasumi.Thermal.Free.network
#print axioms Kasumi.Thermal.Free.shear
