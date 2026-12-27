import BuriedFVRead

/-! Projection uses mass, all three momentum components and total energy. The result is valid at every observation time, including the initial time. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
variable (b : ℝ → ℝ) (y : ℝ) (i : I)
variable (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))

def ConservesAverage (volume : ℝ) (Q : Gauge → ℝ) (q : I → State V)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) : Prop :=
  (∀ i, Q (fun F => (F i).ρ) = volume*(q i).ρ) ∧
  (∀ i u, Q (fun F => (F i).ρ*(F i).v u) = volume*((q i).ρ*(q i).v u)) ∧
  (∀ i, Q (fun F => FrontHeat.E (g L hL i) (F i)) = volume*FrontHeat.E (g L hL i) (q i))

include ht
theorem resolved_terms :
    temp a α (projected a t) (projectedGap a t) i + (B+s i*projected a t)^2/2 =
      cold a α + B^2/2 + seed a*(2*t+B*s i*amp t + (s i)^2*(amp t)^2/2) := by
  rw [projection_mean α ht i]
  unfold projected spread
  linear_combination (s i)^2*(seed a^2-seed a)/2*square_amp ht

theorem energy_projection :
    cell h D b y α t (fun Q => FrontHeat.E (g L hL i) (Q i)) =
      4*FrontHeat.E (g L hL i) (shadow a D (b y) α t i) := by
  rw [read_quad D α b y i h ht 0 0 (1/2) 0 0 (1/2) (fun x => x+L i) (by intro x; ring) _
    (by
      intro Q hz
      norm_num [sensor,quad,FrontHeat.E,FrontHeat.U,g,Fin.sum_univ_three,hz]
      ring),shadow,total D (b y) α L hL (projection_box ht)]
  unfold energy density quad lag
  linear_combination
    -2*j i*(load a+1)*resolved_terms (b y) α i ht - 2*j i*scaled_cold a α -
    2*j i*(2*t+b y*s i*amp t + (s i)^2*(amp t)^2/2)*seed_mass a

theorem projected_state :
    ConservesAverage 4 (cell h D b y α t) (shadow a D (b y) α t) L hL :=
  ⟨fun i => mass_projection D α b y i h ht,
    fun i => momentum_projection D α b y i h ht,
    fun i => energy_projection D α L hL b y i h ht⟩

omit ht in
theorem initial_state :
    ConservesAverage 4 (cell h D b y α 0) (start a D (b y) α) L hL := by
  simpa only [shadow_zero] using
    projected_state D α L hL b y h ⟨le_rfl,(window_pos a).le⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.resolved_terms
#print axioms Kasumi.BuriedFV.energy_projection
#print axioms Kasumi.BuriedFV.projected_state
#print axioms Kasumi.BuriedFV.initial_state
