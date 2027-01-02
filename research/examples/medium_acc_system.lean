import medium_acc_match
import medium_acc_ledger
import medium_acc_inverse
import medium_acc_unique

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def modulus (b P : ℝ) := P/(2*b^2)
def loss (b P : ℝ) (i : Fin 4) := (i.val+1:ℝ)*P/(20*(2*b)^4)

def Matched (b P k : ℝ) (d : Fin 4 → ℝ) : Prop :=
  0 < k ∧ (∀ i, 0 < d i) ∧ k*b^2 + (∑ i, d i*(2*b)^4) = P

def Wet (b P L ρl t : ℝ) : Prop :=
  0 < t ∧ 0 < P*t^4-2*b*ρl*L ∧ b*t^2 < 1

variable {M c b : ℝ} {Q U R V X : ℝ → ℝ} {F : Wave.Profile}
  {P L ρl ρs k t : ℝ} {d : Fin 4 → ℝ}

theorem tune (hb : 0 < b) (hp : 0 < P) : Matched b P (modulus b P) (loss b P) := by
  refine ⟨by unfold modulus; positivity, fun i => by unfold loss; positivity,?_⟩
  rw [Fin.sum_univ_four]
  norm_num [modulus,loss,show (3 : Fin 4).val = 3 from rfl]
  field_simp
  ring

theorem active (hb : 0 < b) (hp : 0 < P) (hl : 0 < ρl) :
    ∃ L s t : ℝ, 0 < L ∧ 0 < s ∧ s < t ∧ ∀ u ∈ Icc s t, Wet b P L ρl u := by
  let T := 1/(1+b)
  have ht : 0 < T := by unfold T; positivity
  have hs : 0 < T/2 := by positivity
  have hq : b*T^2 < 1 := by
    unfold T
    rw [div_pow,one_pow,← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  let a := P*(T/2)^4
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a/(4*b*ρl),T/2,T,by positivity,hs,by linarith,?_⟩
  intro u hu
  refine ⟨hs.trans_le hu.1,?_,(mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hs.le.trans hu.1) hu.2 2) hb.le).trans_lt hq⟩
  have he : 2*b*ρl*(a/(4*b*ρl)) = a/2 := by field_simp; ring
  rw [he]
  have he' : a ≤ P*u^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hu.1 4) hp.le
  linarith

/-- All interfaces use the same b, pressure and time. Arbitrary constitutive
data satisfying the scalar matching law are allowed. -/
structure Experiment (M c b : ℝ) (Q U R V X : ℝ → ℝ) : Prop where
  incidentSide : Inlet M (front M) c Q U
  layer : Resolved M b R V
  inverse : Chart M b R V X
  location : 0 < b
  pressure : 0 < wallP M b R
  unique : ∀ e A B, front M ≤ e → (∀ r ∈ Icc (front M) e, LayerAt (tailK M) A B r) →
    A (front M) = ratio M → B (front M) = slip M+2*front M → B e = 2*e →
    b = e ∧ EqOn R A (Icc (front M) b) ∧ EqOn V B (Icc (front M) b)
  budget : GasBudget M (front M) b R V
  gas : ∀ F : Wave.Profile, ContDiff ℝ 1 F → ∀ t > 0, Joined M c b Q U R V F t
  link : ∀ (F : Wave.Profile) (L ρl ρs k : ℝ) (d : Fin 4 → ℝ) (t : ℝ),
    ContDiff ℝ 1 F → 0 < L → 0 < ρl → 0 < ρs → Matched b (wallP M b R) k d →
    Wet b (wallP M b R) L ρl t →
    Joined M c b Q U R V F t ∧ Receiver b (wallP M b R) L ρl ρs k d t ∧
    Ledger M b R V F L ρl ρs k d t

theorem experiment (hM : 1 < M) : ∃ c b Q U R V X, Experiment M c b Q U R V X := by
  obtain ⟨c,Q,U,hu⟩ := inlet hM (front M)
  obtain ⟨b,R,V,h⟩ := resolve hM
  obtain ⟨X,hx⟩ := chart hM h
  have hb : 0 < b := lt_trans (div_pos (slip_pos hM) (by norm_num)) h.width
  have hp : 0 < wallP M b R := by
    have hr := (h.eqs _ (right_mem_Icc.mpr h.width.le)).1
    have := tailK_pos hM
    unfold wallP
    positivity
  have hg := gas_budget hM h.width h.eqs h.sub (fun r hr => (h.compress r hr).le)
    h.density h.velocity h.wall
  refine ⟨c,b,Q,U,R,V,X,hu,h,hx,hb,hp,
    fun _ _ _ => wall_unique hM h.toTail,hg,fun _ hf _ ht => joined hM hu h hf ht,?_⟩
  rintro F L ρl ρs k d t hf hL hl hs ⟨hk,hd,he⟩ ⟨ht,hp',hq⟩
  have hr := receiver hb hp hL hl hs hk hd he ht hp' hq
  exact ⟨joined hM hu h hf ht,hr,ledger hM h hf.continuous hg hr⟩

theorem coupled_interval (h : Experiment M c b Q U R V X) (hf : ContDiff ℝ 1 F)
    (hl : 0 < ρl) (hs : 0 < ρs) :
    let p := wallP M b R
    ∃ L s t : ℝ, 0 < L ∧ 0 < s ∧ s < t ∧ ∀ u ∈ Icc s t,
      Joined M c b Q U R V F u ∧ Receiver b p L ρl ρs (modulus b p) (loss b p) u ∧
      Ledger M b R V F L ρl ρs (modulus b p) (loss b p) u := by
  obtain ⟨L,s,t,hL,h0,h1,hw⟩ := active h.location h.pressure hl
  exact ⟨L,s,t,hL,h0,h1,fun u h' =>
    h.link F L ρl ρs _ _ u hf hL hl hs (tune h.location h.pressure) (hw u h')⟩

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.tune
#print axioms Kasumi.FreeBoundary.Medium.Driven.active
#print axioms Kasumi.FreeBoundary.Medium.Driven.experiment
#print axioms Kasumi.FreeBoundary.Medium.Driven.coupled_interval
