import PressureWorkEncodedStep

/-! The separately normalized direction has exactly the decoded CG update, including the final zero residual. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {M L a b : ℝ} (hM : 0 < M) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
  (p : Vec V)

variable (e : Encoded V) (hd : 0 < e.den) (hr : 0 < productRD e)
  (hc : 0 < curvature g e M)

open ExactCG

omit [Fintype E] in
theorem decoded_norm :
    dot V (decode p e M L).r (decode p e M L).r = normR e/(L*e.den)^2 := by
  simp only [decode,map_smul,LinearMap.smul_apply,smul_eq_mul,normR]
  ring

include hM hL ha hd hr hc
theorem scaled_beta :
    beta (dot V) (A g) (decode p e M L)*factorD e L =
      normR (shifted g e M a b)*e.den/(L*nextDen g e M a ^2*productRD e) := by
  have hn := active_norm e hr
  have hp := denom_pos g ha e hd hc
  rw [beta,←advance_r g hM hL ha p e hd hr hc (b:=b),decoded_norm,decoded_norm,factorD]
  change normR (shifted g e M a b)/(L*nextDen g e M a)^2 /
    (normR e/(L*e.den)^2) * (normR e/(L*e.den*productRD e))=_
  field_simp
  ring

include hb
theorem advance_d :
    (decode p (shifted g e M a b) M L).p =
      ExactCG.residual (dot V) (A g) (decode p e M L)+
        beta (dot V) (A g) (decode p e M L) • (decode p e M L).p := by
  have hp := denom_pos g ha e hd hc
  let u := shifted g e M a b
  rw [←advance_r g hM hL ha p e hd hr hc (b:=b)]
  change factorD u L • u.d=(1/(L*nextDen g e M a)) • u.r+
    beta (dot V) (A g) (decode p e M L) • (factorD e L • e.d)
  rw [smul_smul,scaled_beta g hM hL ha p e hd hr hc (b:=b)]
  have he : u.d = b⁻¹ • ((nextDen g e M a*productRD e) • u.r+
      (e.den*normR u) • e.d) := rfl
  by_cases hz : u.r=0
  · have hn : normR u=0 := by simp [normR,hz]
    change factorD u L • u.d = (1/(L*nextDen g e M a)) • u.r+
      (normR u*e.den/(L*nextDen g e M a ^2*productRD e)) • e.d
    simp [he,hn,hz]
  have hn : 0 < normR u := dot_pos _ hz
  have hlink : productRD u=b⁻¹*(nextDen g e M a*productRD e*normR u) := next_link ..
  have hf : factorD u L = b/(L*(nextDen g e M a)^2*productRD e) := by
    rw [factorD,hlink,show u.den=nextDen g e M a from rfl]
    field_simp
    ring
  rw [hf,he]
  change _ = (1/(L*nextDen g e M a)) • u.r+
    (normR u*e.den/(L*nextDen g e M a ^2*productRD e)) • e.d
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem decoded_next : decode p (shifted g e M a b) M L =
    nextState (dot V) (A g) (decode p e M L) := by
  have he (r s : ExactCG.State (Vec V)) (hx : r.x=s.x) (hr : r.r=s.r) (hp : r.p=s.p) :
      r=s := by cases r; cases s; congr
  apply he
  · exact advance_x g hM hL ha p e hd hr hc
  · exact advance_r g hM hL ha p e hd hr hc
  exact advance_d g hM hL ha hb p e hd hr hc

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.decoded_norm
#print axioms Kasumi.PressureWork.scaled_beta
#print axioms Kasumi.PressureWork.advance_d
#print axioms Kasumi.PressureWork.decoded_next
