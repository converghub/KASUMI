import bath_emission
import bath_storage
import bath_opening

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release
variable {d e : Branch} {p q : ℝ → ℝ} {u v : Flow} {β γ t m : ℝ}

theorem release_rate (hβ : β ∈ slab) (h : Piston d β q u) (ht : t ∈ slab) :
    relaxation d β q u t ∈ Icc 0.03125 0.03555 := by
  have hg := gross_ceiling d u ht (input_ceiling d ht)
  obtain ⟨he,hr⟩ := piston_uncapped hβ h ht
  have hx : remaining d q u t ≤ 0.137 := by
    rw [heat_split]
    exact (sub_le_self _ (by unfold kinetic; positivity)).trans hg
  rw [hr]
  constructor
  · linarith only [mul_nonneg hβ.1 he.1]
  · linarith only [mul_le_mul hβ.2 hx he.1 zero_le_one]

theorem centered_packet (hβ : β ∈ slab) (h : Piston d β q u) (i : Idx)
    (ht : t ∈ slab) {x : ℝ} (hx : x ∈ slab) : |u i t x - 0.25| ≤ 0.295 := by
  let c : Flow := fun _ _ _ => 0.25
  have kc : RaySystem (mix d) c 0 := by
    refine ⟨fun _ => continuousOn_const,?_,?_⟩
    · intro s _ j
      fin_cases j <;> simp [c,scatter,trace,turn] <;> ring
    · intro j s _ z _ a _ _ _
      simp [c]
  have hi (j : Idx) (z : ℝ) (hz : z ∈ slab) : |(u-c) j 0 z| ≤ 0.25 := by
    change |u j 0 z - 0.25| ≤ 0.25
    rw [h.rays.initial j z hz]
    have hp : |pulse z - 0.25| ≤ 0.25 := by
      apply abs_le.mpr
      constructor <;> linarith only [(pulse_range z hz).1,(pulse_range z hz).2]
    have hz₀ : |(0:ℝ) - 0.25| ≤ 0.25 := abs_le.mpr (by constructor <;> norm_num)
    fin_cases j <;> first | exact hp | exact hz₀
  have hf : Controlled (drive β (net (shockInput d) q) packet u - 0) 0.045 := by
    rw [sub_zero]
    intro j s hs z hz
    have hk := release_rate hβ h hs
    have hb := packet_bound hβ h.rays
    have hz' : 1-z ∈ slab := ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩
    have he := (abs_sub _ _).trans (add_le_add (hb (flipRay j) s hs _ hz') (hb j s hs z hz))
    rw [drive,source,abs_mul,abs_of_nonneg (show 0 ≤ relaxation d β q u s by linarith only [hk.1])]
    exact (mul_le_mul hk.2 he (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact (uniform_estimate (mix_range d) (ray_diff (run_system h.rays) kc) hf hi
    i t ht x hx).trans (by norm_num)

theorem independent_drives (hβ : β ∈ slab) (hγ : γ ∈ slab) (h : Piston d β q u)
    (k : Piston e γ p v) (he : Near u v m) :
    Near (drive β (net (shockInput d) q) packet u) (drive γ (net (shockInput e) p) packet v)
      (0.072*m + 0.0026) := by
  intro i s hs z hz
  have hy : 1-z ∈ slab := ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩
  have ha := release_rate hβ h hs
  have hb := release_rate hγ k hs
  have hc : |relaxation d β q u s - relaxation e γ p v s| ≤ 0.0043 := by
    apply abs_le.mpr
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  let U := u (flipRay i) s (1-z) - u i s z
  let V := v (flipRay i) s (1-z) - v i s z
  have hv : |V| ≤ 0.59 := by
    exact (abs_sub_le _ 0.25 _).trans ((add_le_add (centered_packet hγ k _ hs hy)
      (by rw [abs_sub_comm]; exact centered_packet hγ k _ hs hz : |0.25 - v i s z| ≤ 0.295)).trans
        (by norm_num))
  have hu : |U - V| ≤ m + m := by
    unfold U V
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (he _ s hs _ hy) (he _ s hs _ hz))
  have h₁ : |relaxation d β q u s*U - relaxation d β q u s*V| ≤ 0.072*m := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ relaxation d β q u s by linarith only [ha.1])]
    exact (mul_le_mul (ha.2.trans (show (0.03555:ℝ) ≤ 0.036 by norm_num)) hu
      (abs_nonneg _) (by norm_num)).trans (by linarith)
  have h₂ : |relaxation d β q u s*V - relaxation e γ p v s*V| ≤ 0.0026 := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_mul hc hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact (abs_sub_le _ (relaxation d β q u s*V) _).trans (add_le_add h₁ h₂)

end Kasumi.Bath
end
#print axioms Kasumi.Bath.release_rate
#print axioms Kasumi.Bath.centered_packet
#print axioms Kasumi.Bath.independent_drives
