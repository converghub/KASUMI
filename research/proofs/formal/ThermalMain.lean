import ThermalThreshold
import ThermalUniversal

/-! The threshold and the simultaneous extremizers are statements about
calorimetry on Euler fields. Even restricting admissible cases to weak
and classical solutions with the prescribed actual tracer Mach number,
unit curl component and strictly positive entropy production does not
change the attainable guarantees. -/
noncomputable section
namespace Kasumi.Thermal
open Finset PhaseAffine
open StiffPhase (EOS)

variable {I J : Type*} [Fintype I]
  {L f : I → ℝ} {k : Graph I} {g : Phase I → EOS} {M r : ℝ}
  {F : J → Instrument} {G : Instrument} {A : J → I → ℝ} {t ε : J → ℝ}

def Guarantees (g : Phase I → EOS) (M : ℝ) (k : Graph I) (F : J → Instrument)
    (ε : J → ℝ) (G : Instrument) (r : ℝ) :=
  ∃ R : Rule I J, ∀ u, Realized g M k u → ∀ y, Record F ε y (history k u) →
    |G (history k u) - R (read g u) y| ≤ r

theorem broad {R : Rule I J} (h : Valid g M k F ε G r R) : Guarantees g M k F ε G r :=
  ⟨R,fun u hu => h u hu.1⟩

variable [Fintype J]

theorem physical [Nonempty I] (hk : Design L k) (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M)
    (hF : ∀ j, Reads L (F j) (A j)) (hG : Reads L G f)
    (he : ∀ j, 0 ≤ ε j) :
    Guarantees g M k F ε G r ↔ ∃ R, Valid g M k F ε G r R := by
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨s,a,b,u,v,y,_,_,hb,hu,hv,hr,hy,hy',hd,_⟩ := saddle hk hc hM hF hG he
    have h1 := hR u hu y hy
    rw [hr] at h1
    have hs : s ≤ r := by linarith only [hd,two_points h1 (hR v hv y hy')]
    exact ⟨fun _ y => a + dot b y,fun z hz w hw => (hb z hz w hw).trans hs⟩
  · rintro ⟨R,h⟩
    exact broad h

theorem ambiguity (hk : Design L k) (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M)
    (hL : Function.Injective L) (ht : ∀ j, 0 < t j) (hd : Function.Injective t)
    (hn : Fintype.card J + 2 ≤ Fintype.card I) :
    ∃ u v, Realized g M k u ∧ Realized g M k v ∧ read g u = read g v ∧
      (∀ j x, cumulative k u x (t j) = cumulative k v x (t j)) ∧
      ∀ T : ℝ, 0 < T → (∀ j, t j ≠ T) → ∀ x, cumulative k u x T ≠ cumulative k v x T := by
  obtain ⟨p,q,hp,hq,he,hne⟩ := undersampled hL ht hd hn
  obtain ⟨u,v,hu,hv,hr,hs,hv'⟩ := twins hk hc hM hp hq
  refine ⟨u,v,hu,hv,hr,fun j x => ?_,fun T hT hn' x => ?_⟩
  · rw [hs x _ (ht j).le,hv' x _ (ht j).le,he]
  · rw [hs x _ hT.le,hv' x _ hT.le]
    exact hne T hT hn'

theorem threshold (hk : Design L k) (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M)
    (hL : Function.Injective L) (ht : ∀ j, 0 < t j) (hd : Function.Injective t)
    {T : ℝ} (hT : 0 < T) (hn : ∀ j, t j ≠ T) :
    Guarantees g M k (table t) 0 (sample T) 0 ↔ Fintype.card I ≤ Fintype.card J + 1 := by
  constructor
  · rintro ⟨R,hR⟩
    by_contra! h
    obtain ⟨u,v,hu,hv,hr,he,hne⟩ := ambiguity hk hc hM hL ht hd (by omega)
    let y := fun j => cumulative k u 0 (t j)
    have ha := hR u hu y (fun j => by
      simp [table,sample,history,y,max_eq_left (ht j).le])
    have hb := hR v hv y (fun j => by
      simp [table,sample,history,y,max_eq_left (ht j).le,he])
    rw [hr] at ha
    have hd' := two_points ha hb
    simp [sample,history,max_eq_left hT.le] at hd'
    exact hne T hT hn 0 (sub_eq_zero.mp hd')
  · intro hn'
    obtain ⟨a,b,hb⟩ := identify hk hL ht hd hn' (sample_reads L hT.le) g M
    exact broad hb

/-- One pair before the forecast is specified. Its half gap is the optimal
radius simultaneously for every affine heat filter on this catalogue. -/
theorem simultaneous [Nonempty I] (hk : Design L k) (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M)
    (hL : Function.Injective L) (ht : ∀ j, 0 < t j) (hd : Function.Injective t)
    (hn : Fintype.card I = Fintype.card J + 2) :
    ∃ u v, Realized g M k u ∧ Realized g M k v ∧ read g u = read g v ∧
      (∀ j x, cumulative k u x (t j) = cumulative k v x (t j)) ∧
      (∀ T : ℝ, 0 < T → (∀ j, t j ≠ T) → ∀ x, cumulative k u x T ≠ cumulative k v x T) ∧
      ∀ (G : Instrument) (f : I → ℝ), Reads L G f → ∀ r : ℝ, 0 ≤ r →
        (Guarantees g M k (table t) 0 G r ↔ |G (history k u) - G (history k v)|/2 ≤ r) := by
  obtain ⟨p,q,hp,hq,he,hne,hm⟩ := frontier hL ht hd hn
  obtain ⟨u,v,hu,hv,hr,hs,hv'⟩ := twins hk hc hM hp hq
  refine ⟨u,v,hu,hv,hr,fun j x => ?_,fun T hT hn' x => ?_,fun G f hG r hi => ?_⟩
  · rw [hs x _ (ht j).le,hv' x _ (ht j).le,he]
  · rw [hs x _ hT.le,hv' x _ hT.le]
    exact hne T hT hn'
  have h1 : history k u = chart L p :=
    funext fun x => funext fun _ => hs x _ (le_max_right _ _)
  have h2 : history k v = chart L q :=
    funext fun x => funext fun _ => hv' x _ (le_max_right _ _)
  have hF (j) : Reads L (table t j) (samples L t j) := sample_reads L (ht j).le
  have hz : ∀ j, 0 ≤ (0 : J → ℝ) j := fun _ => le_rfl
  rw [h1,h2,hG p hp,hG q hq,physical hk hc hM hF hG hz,
    exact_risk hk hc hM hF hG hz hi,←duality _ _ _ _ hz hi]
  constructor
  · intro h
    have hz' := h p q hp hq (fun j => by
      change |signal L p (t j) - signal L q (t j)| ≤ 2*0
      simp [he])
    linarith
  · intro h x y hx hy hxy
    exact (hm f x y hx hy hxy).trans (by linarith only [h])

end Kasumi.Thermal
#print axioms Kasumi.Thermal.broad
#print axioms Kasumi.Thermal.physical
#print axioms Kasumi.Thermal.ambiguity
#print axioms Kasumi.Thermal.threshold
#print axioms Kasumi.Thermal.simultaneous
