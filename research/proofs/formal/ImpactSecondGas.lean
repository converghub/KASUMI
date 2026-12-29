import ImpactSecondCell

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Gas entropy with arbitrary transverse tests. The physical entropy
and its constant value in a cell agree away from the initial time.
The traces on a fan use this value even at a collapsed section. -/

def gas (a e : ℝ) (l r : Line) (b : Bool) (g : StiffPhase.EOS) (B : Body) (s : ℝ) :
    Tile where
  flux := fun k z => specific g B z * mass B k z
  rate := 0
  first := fun φ => Entropy.cut φ l r B s a
  last := fun φ => Entropy.cut φ l r B s e
  outer := fun φ => s * exposed a e l r b (mass B) φ
  slip := 0

theorem gas_law {a e : ℝ} {l r : Line} {B : Body} {φ : Scalar} (b : Bool)
    (g : StiffPhase.EOS) (s : ℝ) (h : Panel a e l r B) (ha : a < e)
    (hp : ContDiff ℝ 1 φ) (hy : ∀ z, B.v z 1 = 0)
    (hs : ∀ z ∈ region a e l r, a < z 0 → specific g B z = s) :
    Law φ b a e l r (gas a e l r b g B s)
      (Entropy.edge a e φ l B s) (Entropy.edge a e φ r B s) 0 := by
  have he : work φ (gas a e l r b g B s).flux =ᵐ[volume.restrict (region a e l r)]
      fun z => s * work φ (mass B) z := by
    filter_upwards [Apex.ae_region h.ordered] with z hz
    simp only [work,gas,hs z hz.1 hz.2,Finset.mul_sum,mul_assoc]
  have hz : supply φ (gas a e l r b g B s) = fun _ => 0 := by
    funext z
    simp [supply,gas]
  refine ⟨h.ordered,Integrable.congr (((h.integrable .density hp).1).const_mul s) he.symm,
    by rw [hz]; exact integrableOn_zero,fun _ _ => le_rfl,fun _ _ => le_rfl,
    fun hi => Entropy.cut_zero hi _ _ _ _,fun hi => Entropy.cut_zero hi _ _ _ _,?_,?_⟩
  · intro hc
    simp only [gas,exposed_zero hc,mul_zero]
  have hm (z : X) : mass B 2 z = 0 := by
    change B.ρ z * B.v z 1 = 0
    rw [hy,mul_zero]
  have w := h.weak ha .density hp
  simp only [Channel.flow,Channel.weight,zero_mul,add_zero,exposed_split a e l r b,
    transverse_off a e l r b φ hm,sub_zero] at w
  rw [hz]
  unfold bulk at w ⊢
  rw [integral_congr_ae he,integral_const_mul,w,integral_zero]
  simp only [gas,Pi.zero_apply,add_zero,Entropy.edge,Entropy.cut]
  ring

variable {S : Stack} (w : Window S) (b : Bool) {φ : Scalar}

def gasWall (a e : ℝ) (φ : Scalar) :=
  Entropy.edge a e φ (still w.left) S.incident S.gas.post.entropy

def incoming : Tile :=
  let m := path 0 0 S.gas.s
  beside m (gas w.start 0 (still w.left) m b S.gas.a.g S.incident S.gas.post.entropy)
    (gas w.start 0 m (still 0) b S.gas.a.g S.air S.gas.a.entropy)

theorem incoming_law (hp : ContDiff ℝ 1 φ) :
    Law φ b w.start 0 (still w.left) (still 0) (incoming w b) (gasWall w w.start 0 φ) 0
      (span w.start 0 (path 0 0 S.gas.s) φ * S.gas.a.production S.gas.d) := by
  let m := path 0 0 S.gas.s
  have p : Panel w.start 0 (still w.left) m S.incident := w.before_valid.1.1
  have q : Panel w.start 0 m (still 0) S.air := w.before_valid.1.2.1
  have u := gas_law b S.gas.a.g S.gas.post.entropy p w.early hp (fun _ => rfl)
    (fun z _ _ => S.gas.entropy_before _ _ _ z)
  have v := gas_law b S.gas.a.g S.gas.a.entropy q w.early hp (fun _ => rfl)
    (fun z _ _ => S.gas.a.entropy_branch _ _ z)
  have h := Entropy.continuity p q w.before_valid.1.2.2.2 hp S.gas.post.entropy
  have hs (z : X) : through (mass S.air) m.s z = -S.gas.Z := by
    rw [mass_flux]
    change S.gas.a.ρ * (0-S.gas.a.s S.gas.d) = -S.gas.a.Z S.gas.d
    rw [zero_sub,mul_neg,S.gas.a.rho_s]
  have hj : Entropy.edge w.start 0 φ m S.air S.gas.a.entropy -
      Entropy.edge w.start 0 φ m S.incident S.gas.post.entropy =
      span w.start 0 m φ * S.gas.a.production S.gas.d := by
    rw [←sub_eq_zero.mp h,Entropy.moving hs,Entropy.moving hs,←Incident.identity_incident,
      Incident.incidentRate,id_eq,id_eq]
    ring
  have hr : Entropy.edge w.start 0 φ (still 0) S.air S.gas.a.entropy = 0 :=
    Entropy.impermeable (fun _ => rfl) _ _ _ _
  rw [hr] at v
  simpa only [zero_add] using spatial u v hj

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.gas_law
#print axioms Kasumi.Impact.Film.Second.incoming_law
