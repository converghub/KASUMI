import ConditionIrreducible

/-! An unbounded family using only the sixth power, one common sample time and the same positive rational error radius for every channel and every list size. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {m i j : ℕ}

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

variable {c : ℝ} {r δ q : ℚ}

variable {P : List Device} {f : Device}
variable {Z : List Device}

def lowC : ℚ := vertex (1/64)
def highC : ℚ := vertex (1/32)
def farC : ℚ := vertex (3/32)
def breadth : ℚ := (farC+lowC)^2-(farC-highC)^2
def commonError : ℚ := 3*breadth/2

def slot (r δ : ℚ) : Device :=
  ⟨6,5+r,0,offset r+3*δ^2+commonError,commonError⟩

def gate := slot (3/32) (farC-highC)
def middle := slot 0 lowC
def totalIndex (m : ℕ) := 2*m+1
def guardAt (m i : ℕ) := slot (drift (totalIndex m) (m+i)) (exclusion (totalIndex m))
def strip (m : ℕ) := gate :: middle :: (List.range (m+2)).map (guardAt m)

theorem constants :
    (0:ℝ)<lowC ∧ 2*(lowC:ℝ)<1/2 ∧ (lowC:ℝ)<highC ∧ (highC:ℝ)<1/2 ∧
    (highC:ℝ)<farC ∧ 2<2*(farC:ℝ)-highC ∧ 1≤(breadth:ℝ) ∧
    (lowC:ℝ)^2+breadth<4 := by
  norm_num [lowC,highC,farC,breadth,vertex]

theorem uniform_width : 0<commonError := by
  norm_num [commonError,breadth,lowC,highC,farC,vertex]

def Inside (q δ : ℚ) (c : ℝ) :=
  (δ:ℝ)≤|c-q| ∧ (c-q)^2≤(δ:ℝ)^2+breadth

theorem slot_match (h : Fixed D g y₀ α A) (hd : (0:ℝ)≤δ) (r : ℚ) :
    Match A (slot r δ) ↔ Inside (vertex r) δ (deviation A) := by
  rw [Match,slot]
  dsimp only
  rw [sixth_readout D g y₀ α h,Inside,←sq_le_sq₀ hd (abs_nonneg _),sq_abs,abs_le,commonError]
  push_cast
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem easy_slot (h₁ : (δ:ℝ)≤|c-q|) (h₂ : |c-q|≤1) : Inside q δ c := by
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := constants
  have hu := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr h₂
  rw [sq_abs] at hu
  exact ⟨h₁,by linarith only [hu,hh,sq_nonneg (δ:ℝ)]⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.constants
#print axioms Kasumi.Condition.uniform_width
#print axioms Kasumi.Condition.slot_match
#print axioms Kasumi.Condition.easy_slot
