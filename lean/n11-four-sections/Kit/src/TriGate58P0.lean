import TriSeed58
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
noncomputable section
namespace S11.Tri.Book
def w58 : Work := entryWork 58 s58
theorem c58_0_68 : w58.upto 0 68 := scanned 68 w58.beginning (by decide +kernel)
theorem c58_0_92 : w58.upto 0 92 := scanned 24 c58_0_68 (by decide +kernel)
theorem c58_1_0 : w58.upto 1 0 := scanned 25 c58_0_92 (by decide +kernel)
theorem c58_1_56 : w58.upto 1 56 := scanned 56 c58_1_0 (by decide +kernel)
end S11.Tri.Book
