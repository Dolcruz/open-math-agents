/- Generated from independent exact stack/tree replay. Kernel check remains required. -/
def OMA.prefix_a179831 : List Bool := [
  false, false, false, false, true, false, false, true, true, false, false, false, true, false,
  true, true, false, false, false, true, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, false, false, false, true, true, false,
  false, false, false, false, false, true, true, false, false, false, false, false, true, true,
  false, false, false, false, true, false, false, false, false, false, false, false, false, false,
  false, true, false, false, false, false, false, false, true, false, false, true, true, true,
  false, false, false, false, false, true, false, true, true, false, false, false, false, false,
  false, false, true, true, false, false, false, true, false, false, true, false, false, false,
  true, false, false, true, true, true, false, false, false, true, true, false, false, true,
  false, false, false, false, false, false, true, true, false, false, false, false, false, true,
  true, true, true, false, false, false, false, false, false, true, false, false, false, false,
  true, false, false, false, false, false, false, false, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.prefix_a179831_checked :
    OMA.chk OMA.prefix_a179831 (OMA.rrF^[4] OMA.seed56) 1 = true := by
  decide +kernel
