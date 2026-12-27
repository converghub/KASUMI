import InteriorRankFactors

/-! Every three-site split is a limiting pattern of matched tuples. The inequalities hold at every sufficiently small positive scale with a single fixed first tuple. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable (A : Trio n) {s m₀ : ℝ} {L H : Fin n → ℝ}

def height (A : Trio n) (s m₀ : ℝ) := m₀*(s*(1-s))*baseMass A

theorem height_pos (hs : s∈Ioo (0:ℝ) 1) (hm : 0<m₀) : 0<height A s m₀ :=
  mul_pos (mul_pos hm (mul_pos hs.1 (sub_pos.mpr hs.2))) (base_positive A)

theorem interior_scale (hi : group A i) (hs : s∈Ioo (0:ℝ) 1)
    (hl : a<m₀*part A s i) (hu : m₀*part A s i<b) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      a*size (packed A s h) i<h^2*height A s m₀ ∧
      h^2*height A s m₀<b*size (packed A s h) i := by
  let F := fun h => localWeight A s i*distance (packed A s h) i (remotes A)
  have hc : Continuous F := continuous_const.mul (distance_cont A s i _)
  have hp : 0<F 0 := by
    unfold F
    rw [base_value A s hi]
    exact mul_pos (weight_pos _ _ hs) (base_positive A)
  have he : height A s m₀=m₀*part A s i*F 0 := by
    unfold height F
    rw [base_value A s hi,←part_id A hi s]
    ring
  have h₁ := compare_small ((continuous_const (y:=a)).mul hc)
    (continuous_const (y:=height A s m₀)) (by
      rw [he]
      exact mul_lt_mul_of_pos_right hl hp)
  have h₂ := compare_small (continuous_const (y:=height A s m₀))
    ((continuous_const (y:=b)).mul hc) (by
      rw [he]
      exact mul_lt_mul_of_pos_right hu hp)
  filter_upwards [eventually_mem_nhdsWithin,h₁,h₂] with h hh hx hy
  have hh' : 0<h := hh
  have hw : size (packed A s h) i=h^2*F h := by
    rw [local_factors A hi hs hh',mul_assoc]
  rw [hw,mul_left_comm a,mul_left_comm b]
  exact ⟨mul_lt_mul_of_pos_left hx (by positivity),mul_lt_mul_of_pos_left hy (by positivity)⟩

theorem exterior_scale (hi : ¬ group A i) (hs : s∈Ioo (0:ℝ) 1) (hm : 0<m₀)
    (hl : 0≤a) (hlo : a=0 ∨ a<m₀*part A s i) (hu : m₀*part A s i<b) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      a*size (packed A s h) i<h^2*height A s m₀ ∧
      h^2*height A s m₀<b*size (packed A s h) i := by
  rw [part_zero A hi,mul_zero] at hlo hu
  obtain rfl := hlo.resolve_right (not_lt.mpr hl)
  have hp := height_pos A hs hm
  have hc := compare_small (a:=fun h : ℝ => h^2*height A s m₀)
    ((continuous_id.pow 2).mul continuous_const) ((continuous_const (y:=b)).mul (speed_cont A s i))
    (by simpa only [pow_two,zero_mul] using
      mul_pos hu (outside_positive A s hi))
  filter_upwards [eventually_mem_nhdsWithin,hc] with h hh hx
  have hh' : 0<h := hh
  exact ⟨by rw [zero_mul];positivity,hx⟩

theorem realize (hs : s∈Ioo (0:ℝ) 1) (hm : 0<m₀) (hl : ∀ i, 0≤L i)
    (hlo : ∀ i, L i=0 ∨ L i<m₀*part A s i) (hu : ∀ i, m₀*part A s i<H i) :
    ∃ f : Fin n → ℝ, OpenRow f ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ g, Pairing f g ∧ ∀ i, travel f g i∈Ioo (t*L i) (t*H i) := by
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i,
      L i*size (packed A s h) i<h^2*height A s m₀ ∧
      h^2*height A s m₀<H i*size (packed A s h) i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : group A i
    · apply interior_scale A hi hs _ (hu i)
      rcases hlo i with ht|ht
      · rw [ht]
        have hv : 0<part A s i :=
          pos_of_mul_pos_left ((part_id A hi s).symm ▸ mul_pos hs.1 (sub_pos.mpr hs.2))
            (weight_pos A i hs).le
        exact mul_pos hm hv
      exact ht
    exact exterior_scale A hi hs hm (hl i) (hlo i) (hu i)
  obtain ⟨h,hp,hq⟩ := ((pack_open A hs).and he).exists
  exact ⟨_,hp,local_pair (Nat.zero_lt_of_lt A.mid.isLt) hp hl hq⟩

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.height_pos
#print axioms Kasumi.InteriorRank.interior_scale
#print axioms Kasumi.InteriorRank.exterior_scale
#print axioms Kasumi.InteriorRank.realize
