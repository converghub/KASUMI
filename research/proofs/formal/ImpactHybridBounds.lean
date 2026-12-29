import ImpactHybrid

/-! Order-sharp, sign-aware error estimates and the attainable
interval of the complete heat-reading error at fixed time resolution. -/
noncomputable section
namespace Kasumi.Impact.Hybrid
open Coarse Film Relax Set

variable (d : Setup) {S : Stack} (w : Window S) (h : S.Oriented)
  {N : ℕ} {A B f g : ℝ}

def lower (A : ℝ) (N : ℕ) := -(entryCap (S := S) A+3*scale d w N)
def bound (A B : ℝ) (N : ℕ) := max (-lower d w A N) (exitCap h B)

theorem analytic_bounds (hn : 0 < N) (ha : A ∈ Icc 0 (initialSpace w))
    (hb : B ∈ Icc 0 (finalSpace w)) (hf : f ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1) :
    let E := reading d w A B f g N - physical d w
    lower d w A N ≤ E ∧ E < exitCap h B ∧ |E| ≤ bound d w h A B N := by
  intro E
  have hd : E = _ := defect d w h hn A B f g
  rw [bias] at hd
  obtain ⟨hx,hy⟩ := aperture d w h ha hb hf hg
  obtain ⟨ht,_,hi,hi'⟩ := time_costs d w h hn
  have hlo : lower d w A N ≤ E := by unfold lower; linarith only [ht,hi,hx,hd]
  have hup : E < exitCap h B := by
    linarith only [hi',hy,hd,(time_costs d w h hn).2.1]
  refine ⟨hlo,hup,abs_le.mpr ⟨?_,hup.le.trans (le_max_right _ _)⟩⟩
  exact le_trans (neg_le_neg (le_max_left _ _)) ((neg_neg _).le.trans hlo)

def rangeAt (A B : ℝ) (N : ℕ) :=
  {v | ∃ f ∈ Icc (0:ℝ) 1, ∃ g ∈ Icc (0:ℝ) 1,
    reading d w A B f g N - physical d w = v}

theorem attainable (hn : 0 < N) (ha : A ∈ Icc 0 (initialSpace w))
    (hb : B ∈ Icc 0 (finalSpace w)) :
    rangeAt d w A B N =
      Icc (bias d w N-entryCap (S := S) A) (bias d w N+exitCap h B) := by
  ext v
  have he := all_shifts d w h ha hb
  constructor
  · rintro ⟨f,hf,g,hg,rfl⟩
    rw [defect d w h hn]
    obtain ⟨hl,hr⟩ := aperture d w h ha hb hf hg
    exact ⟨by linarith,by linarith⟩
  rintro ⟨hl,hr⟩
  have hm : v - bias d w N ∈ Icc (-entryCap (S := S) A) (exitCap h B) :=
    ⟨by linarith,by linarith⟩
  rw [←he] at hm
  obtain ⟨f,hf,g,hg,hs⟩ := hm
  exact ⟨f,hf,g,hg,by rw [defect d w h hn,hs,sub_add_cancel]⟩

def correction (A B : ℝ) (N : ℕ) :=
  bias d w N + (exitCap h B - entryCap (S := S) A)/2
def radius (A B : ℝ) := (exitCap h B + entryCap (S := S) A)/2

theorem registration (hn : 0 < N) (ha : A ∈ Icc 0 (initialSpace w))
    (hb : B ∈ Icc 0 (finalSpace w)) (c e : ℝ) :
    (∀ f ∈ Icc (0:ℝ) 1, ∀ g ∈ Icc (0:ℝ) 1,
      |(reading d w A B f g N - c) - physical d w| ≤ e) ↔
    radius h A B + |correction d w h A B N-c| ≤ e := by
  have ha' : 0 ≤ entryCap (S := S) A :=
    mul_nonneg (by norm_num) (mul_nonneg (peak_nonneg _) ha.1)
  have hb' : 0 ≤ exitCap h B :=
    mul_nonneg (by norm_num) (mul_nonneg (peak_nonneg _) hb.1)
  rw [←le_sub_iff_add_le',abs_le]
  unfold correction radius
  constructor
  · intro hp
    have hi (v : ℝ) (hv : v ∈ Icc (bias d w N-entryCap (S := S) A)
        (bias d w N+exitCap h B)) : -e ≤ v-c ∧ v-c ≤ e := by
      rw [←attainable d w h hn ha hb] at hv
      obtain ⟨f,hf,g,hg,rfl⟩ := hv
      rw [sub_right_comm]
      exact abs_le.mp (hp f hf g hg)
    have he : bias d w N-entryCap (S := S) A ≤ bias d w N+exitCap h B := by linarith
    exact ⟨by linarith only [(hi _ (left_mem_Icc.mpr he)).1],
      by linarith only [(hi _ (right_mem_Icc.mpr he)).2]⟩
  rintro ⟨hl,hr⟩ f hf g hg
  have hv : reading d w A B f g N - physical d w ∈ rangeAt d w A B N :=
    ⟨f,hf,g,hg,rfl⟩
  rw [attainable d w h hn ha hb] at hv
  exact abs_le.mpr ⟨by linarith only [hl,hv.1],by linarith only [hr,hv.2]⟩

end Kasumi.Impact.Hybrid
#print axioms Kasumi.Impact.Hybrid.analytic_bounds
#print axioms Kasumi.Impact.Hybrid.attainable
#print axioms Kasumi.Impact.Hybrid.registration
