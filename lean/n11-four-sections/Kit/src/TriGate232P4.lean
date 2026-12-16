import TriGate232P0
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
theorem c232_11_136 : w232.upto 11 136 := scanned 268 c232_10_87 (by decide +kernel)
theorem cover232 : w232.done := scanned 69 c232_11_136 (by decide +kernel)
end S11.Tri.Book
