import Run8603
import TriSeed116
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
def w116 : Work := doubleWork 58 z9305.out s116
theorem c116_3_4 : w116.upto 3 4 := scanned 239 w116.beginning (by decide +kernel)
theorem c116_4_57 : w116.upto 4 57 := scanned 170 c116_3_4 (by decide +kernel)
theorem c116_7_110 : w116.upto 7 110 := scanned 230 c116_4_57 (by decide +kernel)
theorem c116_9_61 : w116.upto 9 61 := scanned 69 c116_7_110 (by decide +kernel)
end S11.Tri.Book
