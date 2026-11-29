import LatticePrefixData

namespace OMA.LatticeGadget

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem prefix_certificate : certificateCheck prefixTable prefixWitnesses 883 = true := by
  decide +kernel

theorem prefix_even_not_three :
    (List.range 883).all (fun n =>
      !(decide (n % 2 = 0)) || (prefixTable n != 3)) = true := by
  decide +kernel

theorem prefix_anchors :
    prefixTable 13 = 3 ∧ prefixTable 36 = 1 ∧ prefixTable 72 = 2 ∧
    prefixTable 73 = 3 ∧ prefixTable 85 = 3 ∧ prefixTable 145 = 3 := by
  decide +kernel

#print axioms prefix_certificate

end OMA.LatticeGadget
