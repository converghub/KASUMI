import BuriedWeakCross

/-! Exchange transverse integrals with the time integral and the moving physical sections, with the continuity and ordering conditions made explicit. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
variable (B : Rect) {a b t₀ t₁ : ℝ}

theorem across_interval {f : Cross → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (h : a ≤ b) :
    across B (fun yz => ∫ x in a..b, f yz x) =
      ∫ x in a..b, across B (fun yz => f yz x) := by
  have h₁ (y : ℝ) : (∫ z in B.z₀..B.z₁, ∫ x in a..b, f (y,z) x) =
      ∫ x in a..b, ∫ z in B.z₀..B.z₁, f (y,z) x :=
    Rectangle.swap B.hz h
      (P:=fun z x => f (y,z) x)
      (hf.comp (((continuous_const (y:=y)).prodMk continuous_fst).prodMk continuous_snd)).continuousOn
  unfold across
  simp_rw [h₁]
  apply Rectangle.swap B.hy h
  apply Continuous.continuousOn
  apply parameter (f:=fun q : ℝ × ℝ => fun z => f (q.1,z) q.2)
  exact hf.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)

theorem across_moving (l u : Wall) {f : Cross → ℝ → ℝ → ℝ}
    (hf : Continuous fun q : (Cross × ℝ) × ℝ => f q.1.1 q.1.2 q.2)
    (ht : t₀ ≤ t₁) (hx : ∀ t ∈ Icc t₀ t₁, l.pos t ≤ u.pos t) :
    across B (fun yz => twoD l u t₀ t₁ (f yz)) =
      twoD l u t₀ t₁ (fun t x => across B (fun yz => f yz t x)) := by
  rw [show across B (fun yz => twoD l u t₀ t₁ (f yz)) =
      (∫ t in t₀..t₁, across B (fun yz => ∫ x in l.pos t..u.pos t, f yz t x)) from
    across_interval B (f:=fun yz t => ∫ x in l.pos t..u.pos t, f yz t x)
      (time_integral l u (f:=f) hf) ht]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t ht'
  exact across_interval B (f:=fun yz x => f yz t x)
    (hf.comp ((continuous_fst.prodMk (continuous_const (y:=t))).prodMk continuous_snd)) (hx t ht')

theorem across_oriented {f : Cross → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (a b : ℝ) :
    across B (fun yz => ∫ x in a..b, f yz x) =
      ∫ x in a..b, across B (fun yz => f yz x) := by
  rcases le_total a b with h|h
  · exact across_interval B hf h
  simp only [intervalIntegral.integral_symm b a]
  have he : ∀ g : Cross → ℝ, across B (fun q => -g q) = -across B g := by
    intro g; simp [across,intervalIntegral.integral_neg]
  rw [he,across_interval B hf h]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.across_interval
#print axioms Kasumi.BuriedWeak.across_moving
#print axioms Kasumi.BuriedWeak.across_oriented
