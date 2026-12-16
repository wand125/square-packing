import Run27897
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
def w0 : Work := finalWork 232 z28242.out
theorem c0_3_13 : w0.upto 3 13 := scanned 370 w0.beginning (by decide +kernel)
theorem c0_9_23 : w0.upto 9 23 := scanned 370 c0_3_13 (by decide +kernel)
theorem cover0 : w0.done := scanned 294 c0_9_23 (by decide +kernel)
end S11.Tri.Book
