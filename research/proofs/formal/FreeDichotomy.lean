import FreeWindow
import FreeSparseNoise

/-! A zero versus one-half dichotomy. Only exact distinct positive
measurements count, even when many additional measurements have
arbitrarily small positive error bars. -/
noncomputable section
namespace Kasumi.Thermal.Free
open Finset PhaseAffine Filter Topology
open StiffPhase (EOS)

variable {J : Type*} [Fintype J] {t ε : J → ℝ} {s m : ℕ} {r B T : ℝ}

theorem small_band (t : J → ℝ) (he : ∀ j, 0 ≤ ε j) (hb : 0 < B) :
    ∃ d : ℝ, 0 < d ∧ d ≤ B ∧ ∀ l ∈ Set.Ioo 0 d, ∀ j, ε j ≠ 0 →
      |0 - response l (t j)| ≤ ε j := by
  have h (j) : ∀ᶠ l in 𝓝 (0:ℝ), ε j ≠ 0 → |0 - response l (t j)| ≤ ε j := by
    by_cases hj : ε j = 0
    · simp [hj]
    have hc : Continuous (fun l => |0 - response l (t j)|) := by unfold response; fun_prop
    have hn : |0 - response 0 (t j)| < ε j := by simpa [response] using (he j).lt_of_ne (Ne.symm hj)
    exact (hc.continuousAt.eventually_lt continuousAt_const hn).mono fun _ hl _ => hl.le
  obtain ⟨d,hd,hm⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr h)
  refine ⟨min d B,lt_min hd hb,min_le_right _ _,fun l hl => ?_⟩
  have hl' : l < d := lt_of_lt_of_le hl.2 (min_le_left _ _)
  exact hm (show l ∈ Metric.ball 0 d by simpa [Real.dist_eq,abs_of_pos hl.1] using hl')

omit [Fintype J] in
theorem band_data {I : Type*} [Fintype I] {L : I → ℝ} {H : ℝ → ℝ} {d : ℝ}
    (hL : ∀ i, L i ∈ Set.Ioo 0 d) (hs : Sparse s (Set.range L) H)
    (hd : ∀ l ∈ Set.Ioo 0 d, ∀ j, ε j ≠ 0 → |0-response l (t j)| ≤ ε j)
    (ht : ∀ j, 0 ≤ t j) (j : J) (hj : ε j ≠ 0) : |0 - H (t j)| ≤ ε j := by
  obtain ⟨K,p,hK,hp,hh⟩ := hs
  rw [hh _ (ht j)]
  apply cluster_mixture hp
  intro i
  obtain ⟨k,hk⟩ := hK i
  exact hd _ (hk ▸ hL k) j hj

/-- For every requested upper horizon H, one graph and one pair
work simultaneously at every point and target time in [S,H]. -/
theorem late_noisy (ht : ∀ j, 0 ≤ t j) (he : ∀ j, 0 ≤ ε j)
    (hm : (times (exactTimes t ε)).card = m) (hs : m+2 ≤ 2*s)
    (hB : 0 < B) (hr : 0 ≤ r) (hr' : r < 1/2) :
    ∃ S : ℝ, 0 < S ∧ ∀ H : ℝ, S ≤ H →
      ∃ (L : Fin (m+2) → ℝ) (k : Graph (Fin (m+2))),
        (∀ i, L i ∈ Set.Ioo 0 B) ∧ StrictMono L ∧ Design L k ∧
        ∀ (g : Phase (Fin (m+2)) → EOS) (M : ℝ), (∀ i, (g i).cv = 1) → 0 ≤ M →
          ∃ u v, ∃ y : J → ℝ, SparseFlow s L g M k u ∧ SparseFlow s L g M k v ∧
            read g u = read g v ∧
            (∀ x j, |y j - cumulative k u x (t j)| ≤ ε j ∧
              |y j - cumulative k v x (t j)| ≤ ε j) ∧
            ∀ x, ∀ T ∈ Set.Icc S H, 2*r < |cumulative k u x T - cumulative k v x T| := by
  obtain ⟨d,hd,hb,hd'⟩ := small_band t he hB
  have hn (j) : 0 ≤ exactTimes t ε j := by unfold exactTimes; split <;> simp [ht]
  obtain ⟨S,hS,hw⟩ := late_flows hn hm hs hd hr hr'
  refine ⟨S,hS,fun H hH => ?_⟩
  obtain ⟨L,k,hL,hl,hk,hw'⟩ := hw H hH
  refine ⟨L,k,fun i => ⟨(hL i).1,(hL i).2.trans_le hb⟩,hl,hk,fun g M hc hM => ?_⟩
  obtain ⟨u,v,hu,hv,hread,hdata,hgap⟩ := hw' g M hc hM
  let y := fun j => if ε j = 0 then cumulative k u 0 (t j) else 0
  refine ⟨u,v,y,hu,hv,hread,fun x j => ?_,hgap⟩
  by_cases hj : ε j = 0
  · have eq : cumulative k u x (t j) = cumulative k v x (t j) := by
      simpa [exactTimes,hj] using hdata x j
    obtain ⟨_,_,hu'⟩ := representation hk hu.1.1
    rw [←eq,hu' _ _ (ht j)]
    simp [y,hj,hu' _ _ (ht j)]
  rw [show y j = 0 by simp [y,hj]]
  exact ⟨band_data hL (sparse_history hk hu x) hd' ht j hj,
    band_data hL (sparse_history hk hv x) hd' ht j hj⟩

def Forecast (s : ℕ) (D : Set ℝ) (t ε : J → ℝ) (T r : ℝ) :=
  ∃ R : (J → ℝ) → ℝ, ∀ H, Sparse s D H → ∀ y : J → ℝ,
    (∀ j, |y j - H (t j)| ≤ ε j) → |H T - R y| ≤ r

variable {D : Set ℝ}

theorem widen {H : ℝ → ℝ} {E : Set ℝ} (h : Sparse s E H) (hd : E ⊆ D) :
    Sparse s D H := by
  obtain ⟨L,p,hL,hp,he⟩ := h
  exact ⟨L,p,fun i => hd (hL i),hp,he⟩

/-- Below the exact sample threshold, every fixed proposed radius
smaller than one half eventually fails at every sufficiently late time. -/
theorem eventual_failure (ht : ∀ j, 0 ≤ t j) (he : ∀ j, 0 ≤ ε j)
    (hB : 0 < B) (hD : Set.Ioo 0 B ⊆ D) (hr : 0 ≤ r) (hr' : r < 1/2)
    (hs : (times (exactTimes t ε)).card+2 ≤ 2*s) :
    ∀ᶠ T : ℝ in atTop, ¬ Forecast s D t ε T r := by
  obtain ⟨S,_,h⟩ := late_noisy ht he rfl hs hB hr hr'
  apply eventually_atTop.mpr
  refine ⟨S,fun T hT => ?_⟩
  obtain ⟨L,k,hL,_,hk,hw⟩ := h T hT
  let e : EOS := ⟨2,0,0,1,by norm_num,le_rfl,one_pos⟩
  obtain ⟨u,v,y,hu,hv,_,hy,hg⟩ := hw (fun _ => e) 0 (fun _ => rfl) le_rfl
  have hl : Set.range L ⊆ D := by rintro _ ⟨i,rfl⟩; exact hD (hL i)
  rintro ⟨R,hR⟩
  have h₁ := hR _ (widen (sparse_history hk hu 0) hl) y (fun j => (hy 0 j).1)
  have h₂ := hR _ (widen (sparse_history hk hv 0) hl) y (fun j => (hy 0 j).2)
  exact (not_le_of_gt (hg 0 T ⟨hT,le_rfl⟩)) (two_points h₁ h₂)

/-- The all-horizon minimax radius is exactly zero or exactly one half.
The prediction rule is allowed to change with the forecast time. -/
theorem dichotomy (ht : ∀ j, 0 ≤ t j) (he : ∀ j, 0 ≤ ε j)
    (hB : 0 < B) (hD : Set.Ioo 0 B ⊆ D) (hn : ∀ l ∈ D, 0 ≤ l) (hr : 0 ≤ r) :
    (∀ T : ℝ, 0 ≤ T → Forecast s D t ε T r) ↔
      2*s ≤ (times (exactTimes t ε)).card+1 ∨ 1/2 ≤ r := by
  constructor
  · intro h
    by_contra! hw
    have hf := eventual_failure ht he hB hD hr hw.2 (s:=s) (by omega)
    obtain ⟨T,hT,hT'⟩ := ((eventually_ge_atTop 0).and hf).exists
    exact hT' (h T hT)
  rintro (hs|hs) T hT
  · obtain ⟨R,hR⟩ := (noisy_threshold ((Set.Ioo_infinite hB).mono hD) hn ht he hT).mpr
      (Or.inr (Or.inr hs))
    exact ⟨R,fun H hH y hy => by rw [hR H hH y hy,sub_self,abs_zero]; exact hr⟩
  refine ⟨fun _ => 1/2,fun H hH y hy => ?_⟩
  obtain ⟨L,p,hL,hp,hh⟩ := hH
  have hq := subprobability (half t ε hT) (fun i => hn _ (hL i)) hp.1 hp.2.le
    (y:=y) (fun j => by rw [← hh _ (ht j)]; exact hy j)
  rw [hh T hT]
  exact le_trans (by simpa [dot] using hq) hs

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.small_band
#print axioms Kasumi.Thermal.Free.band_data
#print axioms Kasumi.Thermal.Free.late_noisy
#print axioms Kasumi.Thermal.Free.widen
#print axioms Kasumi.Thermal.Free.eventual_failure
#print axioms Kasumi.Thermal.Free.dichotomy
