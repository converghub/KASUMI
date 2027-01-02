import medium_tail_certificate
import medium_tail_kernel

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open Global
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℝ e)
    {S : System H} {b : Body}

theorem shear_bound (hx : ∀ x ∈ b.region, |x 0| ≤ 1) :
    Bound (shearSeries he) b.region 3 := by
  refine ⟨by norm_num, fun i x h => ?_⟩
  have hn : ∀ i, ‖e i‖ = 1 := he.1
  have ha : ‖series (fun n => e (n+2)) (x 0)‖ ≤ 1 := by
    simpa using series_tail (shear_orth he) 0 (hx x h)
  have hd : ‖seriesGrad (fun n => e (n+2)) (x 0)‖ ≤ 2 := by
    simpa using seriesGrad_tail (shear_orth he) 0 (hx x h)
  have hl (i : ℕ) : ‖x 0 • e i‖ ≤ 1 := by simpa [norm_smul,hn] using hx x h
  constructor
  · change ‖profile e i (x 0)‖ ≤ 3
    unfold profile
    split
    · exact (hl _).trans (by norm_num)
    · split
      · exact (norm_add_le ..).trans ((add_le_add (hl _) ha).trans (by norm_num))
      · simp
  · intro j
    rw [shear_basis]
    unfold slope
    split
    · split
      · rw [hn]; norm_num
      · split
        · exact (norm_add_le ..).trans ((add_le_add (hn _).le hd).trans (by norm_num))
        · simp
    · simp

def SeenPorts (S : System H) (e : ℕ → H) (N : ℕ) : Prop :=
  ∀ w, Blind e (Finset.range (N+2)) w →
    (∀ x ∈ S.inlet.K, ⟪S.inlet.probe x,w⟫ = 0) ∧
    (∀ k, ∀ x ∈ (S.ports k).K, ⟪(S.ports k).probe x,w⟫ = 0)

theorem shear_resolution (hL : S.L = shearSeries he) (hx : ∀ x ∈ S.b.region, |x 0| ≤ 1)
    {N : ℕ} (hp : SeenPorts S e N) : Resolution S e (Finset.range (N+2))
      (2 / ((N+2).factorial:ℝ)) (2 / ((N+1).factorial:ℝ)) 0 := by
  constructor
  · intro w hw x h
    rw [hL]
    exact (shear_unseen he N (hx x h) hw).1
  · intro w hw x h
    rw [hL]
    exact (shear_unseen he N (hx x h) hw).2
  · intro w hw x h
    rw [(hp w hw).1 x h,abs_zero,zero_mul]
  · intro w hw k x h
    rw [(hp w hw).2 k x h,abs_zero,zero_mul]

theorem shear_path (hL : S.L = shearSeries he) {q : H} (hq : q ∈ Good S.L S.b.region)
    (v : H) : ∃ x, (∀ T : ℝ, 0 ≤ T → Weak S q v T x) ∧
      ∀ T z, Weak S q v T z → EqOn x z (Icc 0 T) := by
  obtain ⟨x,hx⟩ := uniform_path (S:=S) (hL.symm ▸ shear_uniform he S.b) hq v
  refine ⟨x,hx, fun T z hz t ht => ?_⟩
  exact Medium.unique (hx T (ht.1.trans ht.2)) hz ht

theorem shear_enclosure (hL : S.L = shearSeries he) (hx : ∀ x ∈ S.b.region, |x 0| ≤ 1)
    (hne : S.b.region.Nonempty) {N : ℕ} (hp : SeenPorts S e N)
    {T R ε δ : ℝ} {q v : H} {K : ℝ≥0} {y d : ℝ → State H}
    (hq : q ∈ Good S.L S.b.region) (hT : 0 ≤ T) (hr : 0 < R)
    (hj : ∀ t ∈ Icc 0 T, R < 1 + ⟪e 0,(y t).1⟫)
    (hl : LipschitzOnWith K (field S) (trialTube y T R))
    (hcont : ContinuousOn y (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (d t) (Ici t) t)
    (hc : ∀ t ∈ Ico 0 T, Checks S e (Finset.range (N+2)) (y t) (d t)
      (2 / ((N+2).factorial:ℝ)) (2 / ((N+1).factorial:ℝ)) 0 ε)
    (hi : dist (start q v) (y 0) ≤ δ) (hε : 0 ≤ ε) (hR : gronwallBound δ K ε T ≤ R) :
    ∃ x, (∀ s : ℝ, 0 ≤ s → Weak S q v s x) ∧
      (∀ s z, Weak S q v s z → EqOn x z (Icc 0 s)) ∧
      ∀ t ∈ Icc 0 T, Enclosed S (x t) (y t) 3 (gronwallBound δ K ε t) ∧
        FrontMatch S (x t) (y t) (3*gronwallBound δ K ε t) := by
  have hv : trialTube y T R ⊆ valid S := by
    rintro z ⟨t,ht,hz⟩ p _
    rw [hL,shear_volume]
    have hz' : dist z.1 (y t).1 ≤ R :=
      by
        have h := Metric.mem_closedBall.mp hz
        rw [Prod.dist_eq] at h
        exact (le_max_left ..).trans h
    rw [dist_eq_norm] at hz'
    have hb := abs_real_inner_le_norm (e 0) (z.1 - (y t).1)
    rw [he.1,one_mul,inner_sub_right] at hb
    linarith [(abs_le.mp (hb.trans hz')).1,hj t ht]
  have hb : Bound S.L S.b.region 3 := by rw [hL]; exact shear_bound he hx
  have hinv : InvertibleOnGood S.L S.b := by rw [hL]; exact shear_inverse he hne
  obtain ⟨z,hz,hb'⟩ := spatial_bound he (shear_resolution he hL hx hp) hT hr hb hv
    hl hcont hd hc hi hε hR
  obtain ⟨x,hx',hu⟩ := shear_path he hL hq v
  refine ⟨x,hx',hu,fun t ht => ?_⟩
  rw [hu T z hz ht]
  exact ⟨(hb' t ht).1,(hb' t ht).2 hinv⟩

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_bound
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_resolution
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_path
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_enclosure
