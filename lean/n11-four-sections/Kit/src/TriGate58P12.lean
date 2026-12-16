import TriGate58P8
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
theorem c58_7_113 : w58.upto 7 113 := scanned 24 c58_7_89 (by decide +kernel)
theorem c58_9_10 : w58.upto 9 10 := scanned 15 c58_7_113 (by decide +kernel)
theorem c58_9_22 : w58.upto 9 22 := scanned 12 c58_9_10 (by decide +kernel)
theorem c58_9_34 : w58.upto 9 34 := scanned 12 c58_9_22 (by decide +kernel)
end S11.Tri.Book
