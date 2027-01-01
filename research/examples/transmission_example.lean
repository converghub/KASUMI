import transmission_check

/-! Numerical witnesses for the published pressure-4 run. Decimal
literals are exact rationals. The kernel verifies every inequality. -/
noncomputable section
namespace Kasumi.Transmission
open Set

def tank : Problem where
  gas := ⟨1,0,by norm_num,le_rfl,by norm_num⟩
  water := ⟨2,0,by norm_num,le_rfl,by norm_num⟩
  solid := ⟨2,1/2,by norm_num,by norm_num,by norm_num⟩
  p := 4
  L := 1
  gw := ⟨by norm_num,le_rfl,Or.inl (by norm_num)⟩
  ws := ⟨le_rfl,by norm_num,Or.inr (by norm_num)⟩
  incident := by norm_num
  thickness := by norm_num
  mild := by norm_num

set_option maxHeartbeats 2000000 in
theorem gas_water (u : Run tank) :
    u.q ∈ Icc 4.8551719021032148977037287999784197 4.8551719021032148977037287999784198 := by
  have inc : Box tank.gas tank.p
      4 4
      0.500000000000000000000000000000000000000000000000 0.500000000000000000000000000000000000000000000000 := by
    apply enclose_J (by norm_num [tank,mem_Icc]) <;> norm_num [pressure,tank]
  have al : Box tank.gas 4.8551719021032148977037287999784197
      4.8551719021032148977037287999784197 4.8551719021032148977037287999784197
      0.453834695453969414511746783646824446634987749269 0.453834695453969414511746783646824446634987749270 := by
    apply enclose_J (by norm_num [tank,mem_Icc]) <;> norm_num [pressure,tank]
  have bl : Box tank.water 4.8551719021032148977037287999784197
      4.8551719021032148977037287999784197 4.8551719021032148977037287999784197
      0.453834695453969414511746783646824446634987749269 0.453834695453969414511746783646824446634987749270 := by
    apply enclose_J (by norm_num [tank,mem_Icc]) <;> norm_num [pressure,tank]
  have ar : Box tank.gas 4.8551719021032148977037287999784198
      4.8551719021032148977037287999784198 4.8551719021032148977037287999784198
      0.453834695453969414511746783646824441961263475394 0.453834695453969414511746783646824441961263475395 := by
    apply enclose_J (by norm_num [tank,mem_Icc]) <;> norm_num [pressure,tank]
  have br : Box tank.water 4.8551719021032148977037287999784198
      4.8551719021032148977037287999784198 4.8551719021032148977037287999784198
      0.453834695453969414511746783646824441961263475394 0.453834695453969414511746783646824441961263475395 := by
    apply enclose_J (by norm_num [tank,mem_Icc]) <;> norm_num [pressure,tank]
  have arrival := enclose_jump (enclose_rest tank.gas) inc
    1.224744871391589049098642037352945695982973740 1.224744871391589049098642037352945695982973741
    (by norm_num) (by norm_num) (by norm_num [tank]) (by norm_num [tank]) (by norm_num)
  have ll := enclose_jump inc al
    0.198693913595266348632434222786200941691226893 0.198693913595266348632434222786200941691226894
    (by norm_num) (by norm_num) (by norm_num [tank]) (by norm_num [tank]) (by norm_num)
  have rl := enclose_jump (enclose_rest tank.water) bl
    1.026050957796322700466207814566744716448547270 1.026050957796322700466207814566744716448547271
    (by norm_num) (by norm_num) (by norm_num [tank]) (by norm_num [tank]) (by norm_num)
  have lr := enclose_jump inc ar
    0.198693913595266348632434222786200963366194122 0.198693913595266348632434222786200963366194123
    (by norm_num) (by norm_num) (by norm_num [tank]) (by norm_num [tank]) (by norm_num)
  have rr := enclose_jump (enclose_rest tank.water) br
    1.026050957796322700466207814566744734146143184 1.026050957796322700466207814566744734146143185
    (by norm_num) (by norm_num) (by norm_num [tank]) (by norm_num [tank]) (by norm_num)
  exact check_match tank.incident u.first (by norm_num [tank]) (by norm_num [tank])
    arrival ll rl lr rr (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
theorem water_solid (u : Run tank) :
    u.r ∈ Icc 4.88873965757150574957 4.88873965757150574958 := by
  have hi := gas_water u
  have inc : Box tank.water u.q
      4.8551719021032148977037287999784197 4.8551719021032148977037287999784198
      0.45383469545396941451174678364682 0.45383469545396941451174678364683 := by
    apply enclose_J hi <;> norm_num [pressure,tank]
  have al : Box tank.water 4.88873965757150574957
      4.88873965757150574957 4.88873965757150574957
      0.45227391965677244772426218809074 0.45227391965677244772426218809075 := by
    apply enclose_J (by norm_num [tank,mem_Icc]) <;> norm_num [pressure,tank]
  have bl : Box tank.solid 4.88873965757150574957
      4.88873965757150574957 4.88873965757150574957
      0.46393751812279834148673183691326 0.46393751812279834148673183691327 := by
    apply enclose_J (by norm_num [tank,mem_Icc]) <;> norm_num [pressure,tank]
  have ar : Box tank.water 4.88873965757150574958
      4.88873965757150574958 4.88873965757150574958
      0.45227391965677244772379962109870 0.45227391965677244772379962109871 := by
    apply enclose_J (by norm_num [tank,mem_Icc]) <;> norm_num [pressure,tank]
  have br : Box tank.solid 4.88873965757150574958
      4.88873965757150574958 4.88873965757150574958
      0.46393751812279834148622659379594 0.46393751812279834148622659379595 := by
    apply enclose_J (by norm_num [tank,mem_Icc]) <;> norm_num [pressure,tank]
  have arrival := enclose_jump (enclose_rest tank.water) inc
    1.02605095779632270046620781456 1.02605095779632270046620781457
    (by norm_num) (by norm_num) (by norm_num [tank]) (by norm_num [tank]) (by norm_num)
  have ll := enclose_jump inc al
    0.00511819012450370465460939994 0.00511819012450370465460939995
    (by norm_num) (by norm_num) (by norm_num [tank]) (by norm_num [tank]) (by norm_num)
  have rl := enclose_jump (enclose_rest tank.solid) bl
    1.02093276767181899581092118937 1.02093276767181899581092118938
    (by norm_num) (by norm_num) (by norm_num [tank]) (by norm_num [tank]) (by norm_num)
  have lr := enclose_jump inc ar
    0.00511819012450370465613020577 0.00511819012450370465613020578
    (by norm_num) (by norm_num) (by norm_num [tank]) (by norm_num [tank]) (by norm_num)
  have rr := enclose_jump (enclose_rest tank.solid) br
    1.02093276767181899581271498618 1.02093276767181899581271498619
    (by norm_num) (by norm_num) (by norm_num [tank]) (by norm_num [tank]) (by norm_num)
  exact check_match (tank.incident.trans u.first.1) u.second (hi.2.trans (by norm_num)) (hi.2.trans (by norm_num))
    arrival ll rl lr rr (by norm_num) (by norm_num)

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.gas_water
#print axioms Kasumi.Transmission.water_solid
