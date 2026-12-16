import TriGate58P0
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
theorem c58_2_54 : w58.upto 2 54 := scanned 57 c58_1_56 (by decide +kernel)
theorem c58_3_63 : w58.upto 3 63 := scanned 68 c58_2_54 (by decide +kernel)
theorem c58_3_87 : w58.upto 3 87 := scanned 24 c58_3_63 (by decide +kernel)
theorem c58_3_111 : w58.upto 3 111 := scanned 24 c58_3_87 (by decide +kernel)
end S11.Tri.Book
