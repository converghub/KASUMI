import ImpactEntropyLaw

/-! Tests of mass with a coefficient that is constant in the interior
of each panel. The coefficient may be a different function of the
physical state in different materials. All integrals are in physical
coordinates, including the integral over a rarefaction. -/
noncomputable section
namespace Kasumi.Impact.Entropy
open Coupled Wedge MeasureTheory

def sample (φ : Scalar) (F : Body → Scalar) (T : Row) : Scalar := fun z =>
  F (T.atPoint z) z * work φ (mass (T.atPoint z)) z

def fluid (g : StiffPhase.EOS) (H : ℝ → ℝ) (B : Body) : Scalar :=
  fun z => H (specific g B z)

def beside (m : Line) (f g : Scalar) : Scalar :=
  fun z => if z 1 ≤ pos m (z 0) then f z else g z

def across (t : ℝ) (f g : Scalar) : Scalar :=
  fun z => if z 0 ≤ t then f z else g z

theorem sample_join (φ : Scalar) (F : Body → Scalar) (L R : Row) (c q : ℝ) :
    sample φ F (L.join R c q) = beside L.east (sample φ F L) (sample φ F R) := by
  funext z
  unfold sample beside
  rw [Row.atPoint]
  split <;> rfl

def cut (φ : Scalar) (l r : Line) (B : Body) (u t : ℝ) :=
  u * slice t (pos l t) (pos r t) (test φ (mass B))

def edge (a b : ℝ) (φ : Scalar) (m : Line) (B : Body) (u : ℝ) :=
  u * face a b m (test φ (mass B))

structure Balance (a b : ℝ) (l r : Line) (f : Scalar) (A B L R Q : ℝ) : Prop where
  ordered : Ordered a b l r
  integrable : IntegrableOn f (region a b l r) volume
  equation : bulk a b l r f + Q = B - A + (R - L)

variable {a b c : ℝ} {l m r : Line} {f g φ : Scalar}
variable {A B C D L R M N Q P J : ℝ}

namespace Balance

theorem join (h : Balance a b l m f A B L M Q) (k : Balance a b m r g C D N R P)
    (e : N - M = J) :
    Balance a b l r (beside m f g) (A+C) (B+D) L R (Q+P+J) := by
  obtain ⟨hi,he⟩ := Partition.merge_space (k := beside m f g) h.ordered k.ordered
    h.integrable k.integrable (fun _ => rfl)
  refine ⟨fun t ht => (h.ordered _ ht).trans (k.ordered _ ht),hi,?_⟩
  rw [he]
  linear_combination h.equation + k.equation - e

theorem closed (h : Balance a b l r f A B L R Q) (hl : L = 0) (hr : R = 0) :
    Balance a b l r f A B 0 0 Q := by rwa [hl,hr] at h

theorem adjacent (h : Balance a b l m f A B 0 0 Q) (k : Balance a b m r g C D 0 0 P) :
    Balance a b l r (beside m f g) (A+C) (B+D) 0 0 (Q+P) := by
  simpa only [add_zero] using h.join k (sub_self _)

theorem append (h : Balance a b l r f A B 0 0 Q) (k : Balance b c l r g C D 0 0 P)
    (ha : a ≤ b) (hb : b ≤ c) (e : B = C) :
    Balance a c l r (across b f g) A D 0 0 (Q+P) := by
  obtain ⟨hi,he⟩ := Partition.merge_time (k := across b f g) ha hb h.ordered k.ordered
    h.integrable k.integrable (fun _ => rfl)
  refine ⟨?_,hi,?_⟩
  · intro t ht
    rcases le_total t b with hv|hv
    · exact h.ordered t ⟨ht.1,hv⟩
    exact k.ordered t ⟨hv,ht.2⟩
  rw [he]
  linear_combination h.equation + k.equation + e

theorem panel {U : Body} (h : Panel a b l r U) (hab : a < b)
    (hp : ContDiff ℝ 1 φ) (hw : Vanishes φ) (F : Body → Scalar) (u : ℝ)
    (hu : ∀ z ∈ region a b l r, a < z 0 → F U z = u) :
    Balance a b l r (sample φ F (.cell l r U)) (cut φ l r U u a) (cut φ l r U u b)
      (edge a b φ l U u) (edge a b φ r U u) 0 := by
  have he : sample φ F (.cell l r U) =ᵐ[volume.restrict (region a b l r)]
      fun z => u * work φ (mass U) z := by
    filter_upwards [Apex.ae_region h.ordered] with z hz
    change F U z * _ = _
    rw [hu z hz.1 hz.2]
    rfl
  refine ⟨h.ordered,Integrable.congr (((h.integrable .density hp).1).const_mul u) he.symm,?_⟩
  have e := h.weak hab .density hp
  simp only [Channel.flow,Channel.weight,zero_mul,add_zero,walls_zero hw] at e
  unfold bulk at e ⊢
  rw [integral_congr_ae he,integral_const_mul,e]
  unfold cut edge
  ring

end Balance

variable {U V : Body} {s : ℝ}

theorem cut_zero (h : ∀ z : X, z 0 = s → φ z = 0) (l r : Line) (U : Body) (u : ℝ) :
    cut φ l r U u s = 0 := by
  change u * (Row.cell l r U).sectionAt .density φ s = _
  rw [Row.end_zero _ _ h,mul_zero]

theorem edge_zero (h : ∀ z : X, z 1 = s → φ z = 0) (a b : ℝ) (U : Body) (u : ℝ) :
    edge a b φ (still s) U u = 0 := by
  rw [edge,end_face _ _ _ _ h,mul_zero]

theorem moving (h : ∀ z, through (mass U) m.s z = s) (a b : ℝ) (φ : Scalar) (u : ℝ) :
    edge a b φ m U u = u * (span a b m φ * s) := by
  simp only [edge,face,through_test,h,span,integral_mul_const]

theorem impermeable (h : ∀ z, U.v z 0 = m.s) (a b : ℝ) (φ : Scalar) (u : ℝ) :
    edge a b φ m U u = 0 := by
  have e (z : X) : through (mass U) m.s z = 0 := by
    rw [mass_flux,h,sub_self,mul_zero]
  rw [moving e,mul_zero,mul_zero]

theorem continuity {c q : ℝ} (hl : Panel a b l m U) (hr : Panel a b m r V)
    (h : OnFace a m U V c q) (hp : ContDiff ℝ 1 φ) (u : ℝ) :
    edge a b φ m V u - edge a b φ m U u = 0 := by
  have t := face_source hl hr h .density hp
  simp only [Channel.flow,Channel.weight,zero_mul] at t
  rw [edge,edge,←mul_sub,t,mul_zero]

end Kasumi.Impact.Entropy
#print axioms Kasumi.Impact.Entropy.sample_join
#print axioms Kasumi.Impact.Entropy.Balance.join
#print axioms Kasumi.Impact.Entropy.Balance.closed
#print axioms Kasumi.Impact.Entropy.Balance.adjacent
#print axioms Kasumi.Impact.Entropy.Balance.append
#print axioms Kasumi.Impact.Entropy.Balance.panel
#print axioms Kasumi.Impact.Entropy.cut_zero
#print axioms Kasumi.Impact.Entropy.edge_zero
#print axioms Kasumi.Impact.Entropy.moving
#print axioms Kasumi.Impact.Entropy.impermeable
#print axioms Kasumi.Impact.Entropy.continuity
