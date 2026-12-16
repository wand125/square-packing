import TriGate58P20
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
theorem c58_11_57 : w58.upto 11 57 := scanned 28 c58_11_29 (by decide +kernel)
theorem c58_11_81 : w58.upto 11 81 := scanned 24 c58_11_57 (by decide +kernel)
theorem c58_11_105 : w58.upto 11 105 := scanned 24 c58_11_81 (by decide +kernel)
theorem cover58 : w58.done := scanned 12 c58_11_105 (by decide +kernel)
end S11.Tri.Book
