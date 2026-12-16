import Run23045
import TriSeed232
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
def w232 : Work := doubleWork 116 z23097.out s232
theorem c232_2_53 : w232.upto 2 53 := scanned 293 w232.beginning (by decide +kernel)
theorem c232_5_50 : w232.upto 5 50 := scanned 370 c232_2_53 (by decide +kernel)
theorem c232_9_14 : w232.upto 9 14 := scanned 370 c232_5_50 (by decide +kernel)
theorem c232_10_87 : w232.upto 10 87 := scanned 292 c232_9_14 (by decide +kernel)
end S11.Tri.Book
