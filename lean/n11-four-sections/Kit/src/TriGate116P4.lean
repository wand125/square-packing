import TriGate116P0
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
theorem c116_10_5 : w116.upto 10 5 := scanned 63 c116_9_61 (by decide +kernel)
theorem c116_10_54 : w116.upto 10 54 := scanned 49 c116_10_5 (by decide +kernel)
theorem c116_10_87 : w116.upto 10 87 := scanned 33 c116_10_54 (by decide +kernel)
theorem c116_11_25 : w116.upto 11 25 := scanned 57 c116_10_87 (by decide +kernel)
end S11.Tri.Book
