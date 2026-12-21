import TransportAudit.FiveSystem

noncomputable section
namespace TransportAudit.Five

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma check0 : Certified 0 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma check1 : Certified 1 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma check2 : Certified 2 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma check3 : Certified 3 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma check4 : Certified 4 := by decide +kernel

theorem all_checked (i : I) : Certified i := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4

end TransportAudit.Five
