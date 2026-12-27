import PressureExactRead

/-! Total exact comparison of the maximum saved-work error over a continuous storage segment against any rational threshold. A witness is returned even at rational contact. -/
namespace Kasumi.PressureExact
open PressureWork

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {a : Data V E} (c : Engine a) (q : ℚ)

theorem terminates : Eventual (observe c) q initial := by
  obtain ⟨x,hx,hp⟩ := has_peak a
  exact initial_complete (calibrated_mesh c) hx hp (has_rational_peak a hx hp)

def solve : Report := search (observe c) q initial (terminates c q)

def decision : Ordering := sign q (solve c q)

theorem verified : Certificate (objective a) q (solve c q) := by
  obtain ⟨x,hx,hp⟩ := has_peak a
  exact initial_correct (calibrated_mesh c) hx hp (terminates c q)

theorem decides : ExactOrder (objective a) q (decision c q) := by
  obtain ⟨x,hx,hp⟩ := has_peak a
  exact exact_sign (verified c q) hx hp

theorem compare_maximum {x : ℝ} (hx : x ∈ Domain) (hp : PeakAt (objective a) x) :
    (decision c q = .lt ↔ objective a x < q) ∧
    (decision c q = .eq ↔ objective a x = q) ∧
    (decision c q = .gt ↔ (q:ℝ) < objective a x) :=
  comparison_at_peak (verified c q) hx hp

theorem rational_witness (he : decision c q=.eq) :
    let r := solve c q
    (r.atParam:ℝ) ∈ Domain ∧ lower r=q ∧ upper r=q ∧
      objective a r.atParam=q ∧ PeakAt (objective a) r.atParam :=
  ⟨(verified c q).inside,equality_witness (verified c q) he⟩

theorem strict_cost {x : ℝ} (hx : x ∈ Domain) (hp : PeakAt (objective a) x)
    {n : ℕ} (hn : scale a/(2:ℝ)^(n+1) < |objective a x-q|) :
    (solve c q).window.depth ≤ n :=
  depth_bound (calibrated_mesh c) hx hp (terminates c q) (Or.inl hn)

theorem contact_cost {p d : ℕ} (hd : 0 < d) (hx : (p:ℝ)/d ∈ Domain)
    (hp : PeakAt (objective a) ((p:ℝ)/d)) {n : ℕ} (hn : (p+d)^2 < 2^n) :
    (solve c q).window.depth ≤ n :=
  depth_bound (calibrated_mesh c) hx hp (terminates c q) (Or.inr ⟨p,d,hd,rfl,hn⟩)

theorem denominator_cost {r : ℚ} (hr : (r:ℝ) ∈ Domain) (hp : PeakAt (objective a) r)
    {n : ℕ} (hn : 4*r.den^2 < 2^n) : (solve c q).window.depth ≤ n := by
  have hd : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have h₀ := hr.2
  rw [ratio_of_nonneg hr.1,div_le_iff₀ hd,one_mul] at h₀
  have hs : r.num.toNat ≤ r.den := by exact_mod_cast h₀
  have hb := Nat.pow_le_pow_left (Nat.add_le_add_right hs r.den) 2
  have hh : (r.num.toNat+r.den)^2 < 2^n := by
    apply lt_of_le_of_lt hb
    rw [show (r.den+r.den)^2 = 4*r.den^2 by ring]
    exact hn
  exact depth_bound (calibrated_mesh c) hr hp (terminates c q) (rational_resolved hr.1 hh)

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.terminates
#print axioms Kasumi.PressureExact.verified
#print axioms Kasumi.PressureExact.decides
#print axioms Kasumi.PressureExact.compare_maximum
#print axioms Kasumi.PressureExact.rational_witness
#print axioms Kasumi.PressureExact.strict_cost
#print axioms Kasumi.PressureExact.contact_cost
#print axioms Kasumi.PressureExact.denominator_cost
