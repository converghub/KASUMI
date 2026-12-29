import FreeNetwork
import FreeCompact

/-! Small physical counterexamples are complete for a uniform bound
over an unbounded number of phases. A single affine rule is enough
even if competing rules can inspect the graph and side data. -/
noncomputable section
namespace Kasumi.Thermal.Free
open PhaseAffine PhaseDrag Finset
open StiffPhase (EOS)

variable {J : Type*} [Fintype J] {t ε : J → ℝ} {T r M : ℝ}
  {g : Phase (Budget J) → EOS}

def FitsHeat (k : Graph (Budget J)) (u : Fluid (Phase (Budget J)))
    (t ε y : J → ℝ) := ∀ j, |y j - cumulative k u 0 (t j)| ≤ ε j

/-- The same finite list of positive rates supports both lower witnesses.
The list can depend on the radius being refuted. -/
theorem counterexample (ht : ∀ j, 0 ≤ t j) (hT : 0 ≤ T) (he : ∀ j, 0 ≤ ε j)
    (hr : 0 ≤ r) (hn : ¬ Uniform t ε T r) :
    ∃ (L : Budget J → ℝ) (k : Graph (Budget J)), Design L k ∧
      ∀ (g : Phase (Budget J) → EOS) (M : ℝ), (∀ i, (g i).cv = 1) → 0 ≤ M →
      ∃ u v y, Realized g M k u ∧ Realized g M k v ∧ read g u = read g v ∧
        FitsHeat k u t ε y ∧ FitsHeat k v t ε y ∧
        2*r < |cumulative k u 0 T - cumulative k v 0 T| := by
  let X := Set.Ioi (0:ℝ)
  let A := fun j (l : X) => response l (t j)
  let f := fun l : X => response l T
  have hh : ¬ Dual A ε f r := by
    rintro ⟨a,b,h⟩
    exact hn ⟨a,b,include_zero fun l hl => h ⟨l,hl⟩⟩
  obtain ⟨z,p,q,hp,hq,hc,hd⟩ := obstruction he hr hh
  let L := fun i => (z i).val
  obtain ⟨k,hk⟩ := design L (fun i => (z i).property)
  obtain ⟨ha,hb⟩ := overlap (A:=samples L t) hp hq hc
  refine ⟨L,k,hk,fun g M hg hM => ?_⟩
  obtain ⟨u,v,hu,hv,hs,h₁,h₂⟩ := twins hk hg hM hp hq
  let y := middle (see (samples L t) p) (see (samples L t) q)
  refine ⟨u,v,y,hu,hv,hs,fun j => ?_,fun j => ?_,?_⟩
  · rw [h₁ _ _ (ht j)]
    exact ha.2 j
  · rw [h₂ _ _ (ht j)]
    exact hb.2 j
  · rw [h₁ _ _ hT,h₂ _ _ hT]
    exact hd

/-- A family of predictors may specialize to the entire interaction graph. -/
def Informed (g : Phase (Budget J) → EOS) (M : ℝ) (t ε : J → ℝ) (T r : ℝ) :=
  ∀ k : Graph (Budget J), Law k → ∃ R : Rule (Budget J) J,
    ∀ u, Realized g M k u → ∀ y, FitsHeat k u t ε y →
      |cumulative k u 0 T - R (read g u) y| ≤ r

theorem informed (ht : ∀ j, 0 ≤ t j) (hT : 0 ≤ T) (he : ∀ j, 0 ≤ ε j)
    (hr : 0 ≤ r) (hg : ∀ i, (g i).cv = 1) (hM : 0 ≤ M) :
    Informed g M t ε T r ↔ Uniform t ε T r := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨_,k,hk,hw⟩ := counterexample ht hT he hr hn
    obtain ⟨u,v,y,hu,hv,hs,ha,hb,hd⟩ := hw g M hg hM
    obtain ⟨R,hR⟩ := h k hk.law
    have h₁ := hR u hu y ha
    rw [hs] at h₁
    exact (not_le_of_gt hd) (two_points h₁ (hR v hv y hb))
  rintro ⟨a,b,h⟩ k hk
  refine ⟨fun _ y => a + dot b y,fun u hu y hy => ?_⟩
  obtain ⟨hp,z,A,C,hl,hz,hw⟩ := hu.1
  exact shear h ht hT hk hp hl (by rw [hz,superpose,hw.2]) _ hy

def AllShears (t ε : J → ℝ) (T r : ℝ) (R : (J → ℝ) → ℝ) :=
  ∀ (P : Type) [Fintype P] (g : P → EOS) (k : P → P → ℝ) (u : Fluid P)
    (B : ℝ) (z : ℝ → P → ℝ), Law k → PDE g k u → Layout B z u → transverse (z 0) ≤ 1 →
    ∀ x y, (∀ j, |y j - cumulative k u x (t j)| ≤ ε j) →
      |cumulative k u x T - R y| ≤ r

/-- Unknown number of phases, arbitrary symmetric nonnegative graph,
unrestricted initial transverse subspace. The upper and lower classes
have the same admissible radii. -/
theorem universal_shear (ht : ∀ j, 0 ≤ t j) (hT : 0 ≤ T) (he : ∀ j, 0 ≤ ε j)
    (hr : 0 ≤ r) (hg : ∀ i, (g i).cv = 1) (hM : 0 ≤ M) :
    Informed g M t ε T r ↔ ∃ R, AllShears t ε T r R := by
  constructor
  · intro hi
    obtain ⟨a,b,h⟩ := (informed ht hT he hr hg hM).mp hi
    exact ⟨fun y => a + dot b y, fun _ _ _ _ _ _ _ hk hu hl hb x _ hy =>
      shear h ht hT hk hu hl hb x hy⟩
  rintro ⟨R,h⟩ k hk
  refine ⟨fun _ => R,fun u hu y hy => ?_⟩
  obtain ⟨hp,z,A,C,hl,hz,hw⟩ := hu.1
  exact h _ g k u _ z hk hp hl (by rw [hz,superpose,hw.2]) 0 y hy

/-- The number of vertices required for a refutation is independent
of the graph being estimated and of all tolerances. -/
theorem phase_count (J : Type*) [Fintype J] :
    Fintype.card (Phase (Budget J)) = 4 * (Fintype.card J + 2)^2 + 1 := by
  simp [Phase,Node,Budget,Fintype.card_prod]
  ring

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.counterexample
#print axioms Kasumi.Thermal.Free.informed
#print axioms Kasumi.Thermal.Free.universal_shear
#print axioms Kasumi.Thermal.Free.phase_count
