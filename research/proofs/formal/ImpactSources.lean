import ImpactPair

/-! The weak balance with arbitrary tested work and dissipation. Pairing
is done after taking the actual per-stream divergences. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

variable {d : Setup} {a e : ℝ} {T : Ribbon} {φ : Scalar} {l r : Line}

theorem gas_surplus {R : Row} (h : R.valid a e) (ha : a < e) (j : Channel)
    (hp : ContDiff ℝ 1 φ) : surplus a e j φ R = 0 := by
  unfold surplus net waves
  linear_combination -(Row.balance ha h j hp)

theorem bath_surplus (d : Setup) (A : Fluid) (u : ℝ) (ha : a < e)
    (ho : Ordered a e l r) (b : Bool) (j : Channel) (hp : ContDiff ℝ 1 φ) :
    surplus a e j φ (.cell l r (wet d A u b false)) +
      surplus a e j φ (.cell l r (wet d A u b true)) =
    2 * j.weight * dissipation d a e φ (.liquid l r A u) := by
  simp only [surplus,zero_waves _ _ _ _ _ (wet_work d A u b _),mul_zero,sub_zero]
  rw [pair_cell ha ho (wet_smooth d A u b false) (wet_smooth d A u b true) j hp]
  simp only [wet_pair,wet_integral d A j ho hp,dissipation,distributed,structural,
    water,steel,zero_mul,add_zero]

theorem plate_surplus (d : Setup) (A : Solid.Material) {v : ℝ} (hv : v < A.c)
    (ha : a < e) (ho : Ordered a e l r) (b : Bool) (j : Channel) (hp : ContDiff ℝ 1 φ) :
    surplus a e j φ (.cell l r (plate d A v b)) =
      j.weight * dissipation d a e φ (.solid l r A v) := by
  rw [surplus,zero_waves _ _ _ _ _ (plate_work d A v b),mul_zero,sub_zero,
    weak_cell ha ho (plate_smooth d A v b) j hp]
  simp only [plate_rate d A hv,plate_integral,dissipation,distributed,structural,
    water,steel,zero_mul,zero_add]

theorem dissipation_join (d : Setup) (a e : ℝ) (φ : Scalar) (L R : Ribbon) (c q : ℝ) :
    dissipation d a e φ (L.join R c q) = dissipation d a e φ L + dissipation d a e φ R := by
  simp only [dissipation,distributed,structural,water,steel]
  ring

theorem combined (h : Valid d a e T) (ha : a < e) (b : Bool) (j : Channel)
    (hp : ContDiff ℝ 1 φ) :
    surplus a e j φ (sheet d b false T) + surplus a e j φ (sheet d b true T) =
      2*j.weight * dissipation d a e φ T := by
  induction T with
  | gas R =>
    simp only [sheet,gas_surplus h.1 ha j hp,dissipation,distributed,structural,
      water,steel,zero_mul,mul_zero,zero_add]
  | liquid l r A u => exact bath_surplus d A u ha h b j hp
  | solid l r A v =>
    rw [sheet,sheet,plate_surplus d A h.2 ha h.1 b j hp]
    ring
  | join L R c q hL hR =>
    rw [surplus_join h _ false j hp,surplus_join h _ true j hp,dissipation_join]
    rw [Valid] at h
    linear_combination hL h.1 + hR h.2.1

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.gas_surplus
#print axioms Kasumi.Impact.Film.bath_surplus
#print axioms Kasumi.Impact.Film.plate_surplus
#print axioms Kasumi.Impact.Film.dissipation_join
#print axioms Kasumi.Impact.Film.combined
