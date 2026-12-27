import ConditionReach
import ConditionTargets

/-! Each arbitrary polynomial band is now a genuine constraint on the physical product. In particular the calibrated device formula holds for all origins. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {S : List Band} {P : List Device}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {l u t K : ℝ} {H : List ℝ}

def Conforms (o : PressureScan.Data) (S : List Band) (A : Train a) :=
  FitsScan D g y₀ α A o.n o.s o.ε (realRow o.raw) ∧
    ∀ b∈S, Holds b (Buried.product A)

def Extremes (o : PressureScan.Data) (S : List Band) :=
  Envelope (matrices o) S (limitsQ o)

theorem calibrated (h : Basis o a) :
    Measured D g y₀ α o P A ↔ Conforms D g y₀ α o (tests o P) A := by
  rw [Measured,Conforms]
  exact and_congr_right fun hs => (readings (pinned_of_fits D g y₀ α h hs) P).symm

theorem conforms_iff (h : Basis o a) (S : List Band) (x : ℝ) :
    Legal (matrices o) S (limitsQ o) x ↔
      ∃ A : Train a, Conforms D g y₀ α o S A ∧ x=Buried.product A := by
  have hn := h.length
  have he := (plain_iff (x:=x) h).trans (slice_iff D g y₀ α (by omega) h.sample h.count)
  constructor
  · rintro ⟨hx,hf,hb⟩
    obtain ⟨A,hh,hp⟩ := he.mp ⟨hx,hf⟩
    rw [hp] at hb
    exact ⟨A,⟨hh,hb⟩,hp⟩
  rintro ⟨A,⟨hh,hb⟩,hp⟩
  obtain ⟨hx,hf⟩ := he.mpr ⟨A,hh,hp⟩
  rw [hp] at hx hf ⊢
  exact ⟨hx,hf,hb⟩

theorem broad_iff (h : Basis o a) (S : List Band) :
    Possible (matrices o) S (limitsQ o) ↔ ∃ A : Train a, Conforms D g y₀ α o S A := by
  constructor
  · rintro ⟨x,hx,hs⟩
    obtain ⟨A,ha,_⟩ := (conforms_iff D g y₀ α h S x).mp ⟨hx,hs⟩
    exact ⟨A,ha⟩
  rintro ⟨A,hA⟩
  exact ⟨_,(conforms_iff D g y₀ α h S _).mpr ⟨A,hA,rfl⟩⟩

theorem extrema_of (h : Basis o a) (ha : Conforms D g y₀ α o S A) :
    ∃ l u, Extremes o S l u := envelope ((broad_iff D g y₀ α h S).mpr ⟨A,ha⟩)

theorem preimage (h : Basis o a) (he : Extremes o S l u) :
    ∃ l' u', Limits a o.n o.s o.ε (realRow o.raw) l' u' ∧ l'≤l ∧ u≤u' := by
  have hn := h.length
  have hl := he.lower.legal
  have hu := he.upper.legal
  have hc := (plain_iff h).mp ⟨hl.1,hl.2.1⟩
  have hd := (plain_iff h).mp ⟨hu.1,hu.2.1⟩
  obtain ⟨p,q,h₀⟩ := (available (by omega : 0<o.n) h.sample).mp ⟨l,hc⟩
  exact ⟨p,q,h₀,((h₀.exact _).mp hc).1,((h₀.exact _).mp hd).2⟩

theorem broad_factor (h : Basis o a) (he : Extremes o S l u) (ht : 0≤t) :
    0<l ∧ 0≤slopeAt o a t := by
  have hn := h.length
  obtain ⟨p,q,h₀,hs,_⟩ := preimage h he
  exact ⟨(limits_first h₀).trans_le hs,limits_factor h₀ ht (by omega)⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.calibrated
#print axioms Kasumi.Condition.conforms_iff
#print axioms Kasumi.Condition.broad_iff
#print axioms Kasumi.Condition.extrema_of
#print axioms Kasumi.Condition.preimage
#print axioms Kasumi.Condition.broad_factor
