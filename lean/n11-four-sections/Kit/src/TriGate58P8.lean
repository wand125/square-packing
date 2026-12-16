import TriGate58P4
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
theorem c58_5_11 : w58.upto 5 11 := scanned 76 c58_3_111 (by decide +kernel)
theorem c58_6_16 : w58.upto 6 16 := scanned 64 c58_5_11 (by decide +kernel)
theorem c58_7_65 : w58.upto 7 65 := scanned 108 c58_6_16 (by decide +kernel)
theorem c58_7_89 : w58.upto 7 89 := scanned 24 c58_7_65 (by decide +kernel)
end S11.Tri.Book
