import TriGate116P4
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
theorem c116_11_66 : w116.upto 11 66 := scanned 41 c116_11_25 (by decide +kernel)
theorem c116_11_88 : w116.upto 11 88 := scanned 22 c116_11_66 (by decide +kernel)
theorem cover116 : w116.done := scanned 29 c116_11_88 (by decide +kernel)
end S11.Tri.Book
