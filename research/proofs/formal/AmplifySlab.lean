import Amplify
import SlipHeat
import Slab

/-! The shear-amplifying solution on arbitrary finite space-time
rectangles. The front is at x=0 in the translating coordinates. -/
noncomputable section
namespace Kasumi.AmplifySlab
open Finset Set Real Amplify SlipShock SlipLink Slab
open PhaseDrag (Law)
variable {a b l d r z x : ℝ} (hz : 0 < z) (hb : z < 1) (hs : Side r x)
  (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D c : ℝ) {h : I → I → ℝ} (hh : Law h)

theorem from_space {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc l d, ContinuousAt f x)
    (he : ∀ t x, x ∈ Icc l d → F t x = f x) : Smooth a b l d F := by
  have hc : ContinuousOn (fun y : ℝ × ℝ => f y.2) (Icc a b ×ˢ Icc l d) :=
    fun p hp => ((hf p.2 hp.2).comp continuousAt_snd).continuousWithinAt
  exact hc.congr fun p hp => he p.1 p.2 hp.2

theorem time_zero (r z t x : ℝ) (h : I → I → ℝ) :
    MovingPatch.differential (g L hL) (planar D) (patch r D c z h) none t x = 0 := by
  simp [MovingPatch.differential,patch,gradient,EulerRay.value,rest,PhaseAffine.dot]

theorem side_zero (r z t x : ℝ) (h : I → I → ℝ) :
    MovingPatch.sideFlow (g L hL) (planar D) (patch r D c z h) t x = 0 := by
  simp [MovingPatch.sideFlow,MovingPatch.differential,patch,gradient,EulerRay.value,rest,
    PhaseAffine.dot]

include hz hb
theorem continuous_z (hs : Side r x) : ContinuousAt (Z r z) x := by
  have he : Z r z = fun y => z - coord r z y := funext fun y => (reduce r z y).symm
  rw [he]
  exact continuousAt_const.sub (derivative hz hb hs).continuousAt

theorem continuous_speed (hs : Side r x) : ContinuousAt (speed r z) x := by
  have hc := continuous_z hz hb hs
  exact hc.mul (continuousAt_const.sub (continuousAt_const.mul hc))

include hh
theorem regular (ht : a ≤ b) (hx : l ≤ d) (inside : ∀ x ∈ Icc l d, Side r x) :
    Regular (g L hL) (planar D) (patch r D c z h) a b l d := by
  have hc (x : ℝ) (hx : x ∈ Icc l d) := continuous_z hz hb (inside x hx)
  have hv (x : ℝ) (hx : x ∈ Icc l d) := continuous_speed hz hb (inside x hx)
  have hw : Smooth a b l d (MovingPatch.work (g L hL) (planar D) (patch r D c z h)) := by
    refine from_space (f := fun x => r*(4*(1-r*Z r z x) - ∑ i,L i)*speed r z x) ?_
      (fun t x hp => work hz hb (inside x hp) L hL D c t h)
    intro x hp
    exact (continuousAt_const.mul ((continuousAt_const.mul
      (continuousAt_const.sub (continuousAt_const.mul (hc x hp)))).sub continuousAt_const)).mul
      (hv x hp)
  have hd : Smooth a b l d (MovingPatch.drag (patch r D c z h)) := by
    refine from_space (f:=fun x => 12*Z r z x * speed r z x) ?_
      (fun t x hp => drag hz hb (inside x hp) D c t h)
    exact fun x hp => (continuousAt_const.mul (hc x hp)).mul (hv x hp)
  refine ⟨ht,hx,fun t _ x hp => solves hz hb (inside x hp) L hL D c t hh,?_,?_,?_,?_,
    hw,hd,?_⟩
  · refine from_space (f:=fun x => 4*(1-r*Z r z x) + ∑ i,L i) ?_
      (fun t x hp => internal hz hb (inside x hp) L hL D c t h)
    exact fun x hp => (continuousAt_const.mul
      (continuousAt_const.sub (continuousAt_const.mul (hc x hp)))).add continuousAt_const
  · refine from_space (f:=fun x => (2+r*Z r z x)*(4*(1-r*Z r z x) + ∑ i,L i)) ?_
      (fun t x hp => current hz hb (inside x hp) L hL D c t h)
    intro x hp
    have hr : ContinuousAt (fun y => r*Z r z y) x := continuousAt_const.mul (hc x hp)
    exact (continuousAt_const.add hr).mul
      ((continuousAt_const.mul (continuousAt_const.sub hr)).add continuousAt_const)
  · exact from_space (f:=fun _ => 0) (fun _ _ => continuousAt_const)
      (fun t x _ => time_zero L hL D c r z t x h)
  · apply (ContinuousOn.add hw hd).congr
    intro p hp
    have he := MovingPatch.smooth (solves hz hb (inside _ hp.2) L hL D c p.1 hh)
    rw [time_zero,side_zero,zero_add,sub_zero] at he
    exact he
  exact from_space (f:=fun _ => 0) (fun _ _ => continuousAt_const)
    (fun t x _ => side_zero L hL D c r z t x h)

theorem across (ht : a ≤ b) (hl : l ≤ 0) (hd : 0 ≤ d) :
    Across (g L hL) (planar D) (patch 1 D c z h) (patch (-1) D c z h) a b l 0 d := by
  refine ⟨regular hz hb L hL D c hh ht hl (fun _ hx => Or.inl ⟨rfl,hx.2⟩),
    regular hz hb L hL D c hh ht hd (fun _ hx => Or.inr ⟨rfl,hx.1⟩),
    fun t _ => Amplify.face hz hb L hL D c t h,?_,?_⟩
  · exact intervalIntegrable_const (c:=MovingPatch.reversible (g L hL) (planar D)
      (patch 1 D c z h) (patch (-1) D c z h) 0 0)
  exact intervalIntegrable_const (c:=MovingPatch.heating (g L hL) (planar D)
    (patch 1 D c z h) (patch (-1) D c z h) 0 0)


omit hh
theorem dz (hs : Side r x) : HasDerivAt (Z r z) (-speed r z x) x := by
  have he : Z r z = fun y => z - coord r z y := funext fun y => (reduce r z y).symm
  rw [he]
  simpa only [zero_sub] using (hasDerivAt_const x z).sub (derivative hz hb hs)

theorem primitive (hs : Side r x) (t : ℝ) (h : I → I → ℝ) :
    HasDerivAt (fun y => -6 * (Z r z y)^2) (MovingPatch.drag (patch r D c z h) t x) x := by
  rw [drag hz hb hs D c t h]
  convert ((dz hz hb hs).pow 2).const_mul (-6) using 1
  norm_num
  ring

theorem integral (h : I → I → ℝ) (hx : l ≤ d) (inside : ∀ x ∈ Icc l d, Side r x) :
    quad a b l d (MovingPatch.drag (patch r D c z h)) =
      (b-a)*(-6*Z r z d ^2 - (-6 * Z r z l ^2)) := by
  have e (t : ℝ) : (∫ x in l..d, MovingPatch.drag (patch r D c z h) t x) =
        -6*Z r z d ^2 - (-6 * Z r z l ^2) := by
    have hc : ContinuousOn (MovingPatch.drag (patch r D c z h) t) (Icc l d) := by
      apply ContinuousOn.congr (f := fun x => 12*Z r z x * speed r z x)
      · exact fun x hp => ((continuousAt_const.mul (continuous_z hz hb (inside x hp))).mul
          (continuous_speed hz hb (inside x hp))).continuousWithinAt
      exact fun x hp => drag hz hb (inside x hp) D c t h
    have hd (x : ℝ) (hp : x ∈ Icc l d) := primitive hz hb D c (inside x hp) t h
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (fun x hp => (hd x hp).continuousAt.continuousWithinAt)
      (fun x hp => hd x (mem_Icc_of_Ioo hp))
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hx]; exact hc))
  simp only [quad,e,intervalIntegral.integral_const,smul_eq_mul]

theorem total_drag (h : I → I → ℝ) (a b : ℝ) (hl : l ≤ 0) (hd : 0 ≤ d) :
    (book (g L hL) (planar D) (patch 1 D c z h) (patch (-1) D c z h) a b l 0 d).drag =
      6*(b-a)*(Z 1 z l ^2 - Z (-1) z d ^2) := by
  simp only [book,integral hz hb D c h hl (r:=1) (fun _ hp => Or.inl ⟨rfl,hp.2⟩),
    integral hz hb D c h hd (r:=-1) (fun _ hp => Or.inr ⟨rfl,hp.1⟩),at_zero]
  ring

theorem total_shock (h : I → I → ℝ) (a b l d : ℝ) :
    (book (g L hL) (planar D) (patch 1 D c z h) (patch (-1) D c z h) a b l 0 d).shock =
      (b-a)*(8*z^3/(2-z)) := by
  simp only [book,MovingPatch.heating,planar,patch,Amplify.field,base,one_mul,
    SlipHeat.total L hL D c z hz hb,intervalIntegral.integral_const,smul_eq_mul]

theorem across_bounds (hl : l < 0) (hd : 0 < d) :
    Z (-1) z d < z ∧ z < Z 1 z l := by
  have h1 := exp_lt_one_iff.mpr hl
  have h2 := one_lt_exp_iff.mpr hd
  have hu : 0 < den 1 z l := hz.trans (above hz hb (.inl ⟨rfl,hl.le⟩))
  have hd' : 0 < den (-1) z d := hz.trans (above hz hb (.inr ⟨rfl,hd.le⟩))
  rw [Z,Z,div_lt_iff₀ hd',lt_div_iff₀ hu]
  constructor
  · apply lt_mul_of_one_lt_right hz
    rw [den,neg_one_mul]
    nlinarith only [mul_pos (show 0 < 1 - (-z) by linarith only [hz]) (sub_pos.mpr h2)]
  apply mul_lt_of_lt_one_right hz
  rw [den,one_mul]
  nlinarith only [mul_pos (sub_pos.mpr hb) (sub_pos.mpr h1)]

theorem positives (h : I → I → ℝ) (ht : a < b) (hl : l < 0) (hd : 0 < d) :
    let B := book (g L hL) (planar D) (patch 1 D c z h) (patch (-1) D c z h) a b l 0 d
    0 < B.shock ∧ 0 < B.drag := by
  dsimp only
  rw [total_shock hz hb,total_drag hz hb L hL D c h a b hl.le hd.le]
  obtain ⟨hr,hu⟩ := across_bounds hz hb hl hd
  have hp := (bounds hz hb (r:=-1) (x:=d) (.inr ⟨rfl,hd.le⟩)).1
  have hn : 0 < 2-z := by linarith only [hb]
  have ha := sub_pos.mpr ht
  exact ⟨by positivity, mul_pos (by positivity)
    (sub_pos.mpr (pow_lt_pow_left₀ (hr.trans hu) hp.le (by norm_num)))⟩

omit hz hb
include hh
/-- The same traveling solution works on every finite rectangle about the
front. N is the shock-relative upstream normal Mach number of all three
phases. M is the laboratory Mach number of the chosen upstream phase i. -/
theorem all_mach {N M : ℝ} (hN : 1 < N) (hM : 0 ≤ M) (i : I) :
    ∃ z D c, let U := patch 1 D c z h
             let V := patch (-1) D c z h
             0 < z ∧ z < 1 ∧ gain z = (4*N^2-1)/3 ∧
             (∀ t : ℝ, FrontHeat.mach (g L hL i) (U.q t 0 i) = M ∧
               (∀ k, let Q := U.q t 0 k
                     Q.ρ*(NormalTrace.u (n D).ν Q - D)^2 / ((g L hL k).γ * Q.p) = N^2) ∧
               (∀ k, spin V t 0 k = gain z * spin U t 0 k) ∧
               0 < |spin U t 0 0| ∧
               |spin U t 0 0| < |spin V t 0 0| ∧
               MovingPatch.drag V t 0 = gain z * MovingPatch.drag U t 0) ∧
             ∀ a b l d : ℝ, a < b → l < 0 → 0 < d →
               let B := book (g L hL) (planar D) U V a b l 0 d
               Across (g L hL) (planar D) U V a b l 0 d ∧ B.closes ∧
               B.shock = (b-a)*(8*z^3/(2-z)) ∧
               B.drag = 6*(b-a)*(Z 1 z l ^2 - Z (-1) z d ^2) ∧
               0 < B.shock ∧ 0 < B.drag := by
  obtain ⟨z,D,c,hz,hb,hn,hm⟩ := prescribe hN hM i
  have hlo : 0 < z-0 := by simpa
  have hhi : z-0 < 1 := by simpa
  refine ⟨z,D,c,hz,hb,gain_mach hz hb (hn 0),?_,?_⟩
  · intro t
    obtain ⟨hs,hs',_⟩ := strict hz hb D c t h
    refine ⟨?_,?_,gain_spin hz hb D c t h,hs,hs',gain_total hz hb D c t h⟩
    · simpa only [patch,Amplify.field,base,sub_zero,hm] using
        mach L hL D c z 0 (r:=1) (.inl rfl) hlo hhi i
    intro k
    simpa only [patch,Amplify.field,base,sub_zero,hn] using
      normalMach L hL D c z 0 (r:=1) (.inl rfl) hlo hhi k
  intro a b l d ht hl hd
  have ha := across hz hb L hL D c hh ht.le hl.le hd.le
  exact ⟨ha,balance ha,total_shock hz hb L hL D c h a b l d,
    total_drag hz hb L hL D c h a b hl.le hd.le,positives hz hb L hL D c h ht hl hd⟩
end Kasumi.AmplifySlab
#print axioms Kasumi.AmplifySlab.from_space
#print axioms Kasumi.AmplifySlab.time_zero
#print axioms Kasumi.AmplifySlab.side_zero
#print axioms Kasumi.AmplifySlab.continuous_z
#print axioms Kasumi.AmplifySlab.continuous_speed
#print axioms Kasumi.AmplifySlab.regular
#print axioms Kasumi.AmplifySlab.across
#print axioms Kasumi.AmplifySlab.dz
#print axioms Kasumi.AmplifySlab.primitive
#print axioms Kasumi.AmplifySlab.integral
#print axioms Kasumi.AmplifySlab.total_drag
#print axioms Kasumi.AmplifySlab.total_shock
#print axioms Kasumi.AmplifySlab.across_bounds
#print axioms Kasumi.AmplifySlab.positives
#print axioms Kasumi.AmplifySlab.all_mach
