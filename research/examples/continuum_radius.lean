import continuum_system

/-! From finite residual tests to a finite enclosure of the full set of
admissible answers. The input cover is a mathematical obligation, including
the regions between mesh points. No unknown exact solution occurs in it. -/
noncomputable section
namespace Kasumi.Continuum
open TestSet Metric Set Validation

variable {B ι : Type*} [MetricSpace B] {S : Set B} {R : B → ι → ℝ} {a : B} {r : ℝ}

/-- The centres are reconstructions of full states. A list of physical
sampling locations alone is not a cover in the state metric. -/
def Radius (S : Set B) (R : B → ι → ℝ) (a : B) (r : ℝ) :=
  ∃ q, ∃ t : Finset B, ∃ d : ℝ, 0 < d ∧
    (∀ x ∈ S ∩ keep R q, ∃ y ∈ t, dist x y < d) ∧ (∀ y ∈ t, dist y a + d ≤ r)

theorem radius_sound (h : Radius S R a r) {x : B} (hx : x ∈ S) (he : R x = 0) :
    dist x a < r := by
  obtain ⟨q,t,d,_,cover,cost⟩ := h
  obtain ⟨y,hy,hd⟩ := cover x ⟨hx,keep_zero he q⟩
  exact (dist_triangle x y a).trans_lt ((add_lt_add_right hd (dist y a)).trans_le
    ((add_comm d _).trans_le (cost y hy)))

/-- No precision is lost by finite covers in the limit of positive slack. -/
theorem radius_iff (h : Confined S R) :
    (∀ x ∈ S, R x = 0 → dist x a ≤ r) ↔ ∀ e : ℝ, 0 < e → Radius S R a (r+e) := by
  classical
  constructor
  · intro hu e he
    have ho : IsOpen (ball a (r+e/2)) := isOpen_ball
    obtain ⟨p,hp⟩ := (open_target h ho).mp fun x hx hz =>
      mem_ball.mpr ((hu x hx hz).trans_lt (lt_add_of_pos_right _ (half_pos he)))
    have hd : 0 < e/4 := by positivity
    obtain ⟨q,t,ht⟩ := h.covers _ hd
    refine ⟨combine p q,t.filter (fun y => dist y a + e/4 ≤ r+e),e/4,hd,?_,
      fun _ hy => (Finset.mem_filter.mp hy).2⟩
    intro x hx
    obtain ⟨k,l⟩ := both R p q hx.2
    obtain ⟨y,hy,hxy⟩ := ht x ⟨hx.1,l⟩
    refine ⟨y,Finset.mem_filter.mpr ⟨hy,?_⟩,hxy⟩
    have hx' := mem_ball.mp (hp ⟨hx.1,k⟩)
    have ht' := dist_triangle y x a
    rw [dist_comm y x] at ht'
    linarith
  intro h' x hx hz
  exact le_of_forall_pos_lt_add fun e he => radius_sound (h' e he) hx hz

/-- A finite table on a coarse cover can screen centres using rounded
residual readings. The gap must include variation across the whole patch. -/
structure Table (B ι : Type*) where
  coarse : TestSet ι
  test : TestSet ι
  centers : Finset B
  mesh : ℝ
  measured : B → ι → ℝ
  gap : B → ι → ℝ

namespace Table
variable (t : Table B ι)

def Covers (S : Set B) (R : B → ι → ℝ) :=
  0 < t.mesh ∧ ∀ x ∈ S ∩ keep R t.coarse, ∃ y ∈ t.centers, dist x y < t.mesh ∧
    ∀ i ∈ t.test.rows, |t.measured y i - R x i| ≤ t.gap y i

def Possible (y : B) := ∀ i ∈ t.test.rows, |t.measured y i| ≤ t.test.tol + t.gap y i

theorem screen (h : t.Covers S R)
    (ok : ∀ y ∈ t.centers, t.Possible y → dist y a + t.mesh ≤ r) :
    Radius S R a r := by
  classical
  refine ⟨combine t.coarse t.test,t.centers.filter t.Possible,t.mesh,h.1,?_,?_⟩
  · intro x hx
    obtain ⟨k,l⟩ := both R t.coarse t.test hx.2
    obtain ⟨y,hy,hd,hg⟩ := h.2 x ⟨hx.1,k⟩
    refine ⟨y,Finset.mem_filter.mpr ⟨hy,fun i hi => ?_⟩,hd⟩
    have h₁ := abs_le.mp (l i hi)
    have h₂ := abs_le.mp (hg i hi)
    rw [abs_le]
    constructor <;> linarith
  · intro y hy
    exact (Finset.mem_filter.mp hy).elim (ok y)

end Table

variable {C E I J : Type*} [MeasurableSpace E] [Fintype C] [Fintype I]
  {P : Problem B C E I J}

theorem certificate (h : Admissible S P) (b : Confined S P.residual) :
    ((∃ x ∈ S, P.Exact x) ∧ ∀ x ∈ S, P.Exact x → dist x a ≤ r) ↔
      Feasible S P.residual ∧ ∀ e : ℝ, 0 < e → Radius S P.residual a (r+e) := by
  rw [exists_iff h b,← radius_iff b]
  exact and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun hx =>
    imp_congr (rows_exact h hx) Iff.rfl)

end Kasumi.Continuum
end
#print axioms Kasumi.Continuum.radius_sound
#print axioms Kasumi.Continuum.radius_iff
#print axioms Kasumi.Continuum.Table.screen
#print axioms Kasumi.Continuum.certificate
