import TriGate58P16
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
theorem c58_10_34 : w58.upto 10 34 := scanned 12 c58_10_22 (by decide +kernel)
theorem c58_10_46 : w58.upto 10 46 := scanned 12 c58_10_34 (by decide +kernel)
theorem c58_11_1 : w58.upto 11 1 := scanned 14 c58_10_46 (by decide +kernel)
theorem c58_11_29 : w58.upto 11 29 := scanned 28 c58_11_1 (by decide +kernel)
end S11.Tri.Book
