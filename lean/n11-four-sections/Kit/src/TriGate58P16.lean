import TriGate58P12
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
theorem c58_9_46 : w58.upto 9 46 := scanned 12 c58_9_34 (by decide +kernel)
theorem c58_9_57 : w58.upto 9 57 := scanned 11 c58_9_46 (by decide +kernel)
theorem c58_10_10 : w58.upto 10 10 := scanned 12 c58_9_57 (by decide +kernel)
theorem c58_10_22 : w58.upto 10 22 := scanned 12 c58_10_10 (by decide +kernel)
end S11.Tri.Book
