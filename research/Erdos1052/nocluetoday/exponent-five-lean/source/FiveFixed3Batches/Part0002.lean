import FiveFixed3

/-! Finite certificates for the exponent-five support. -/
namespace FiveFixed3.Kernel
noncomputable section
def tree14 : SharpCert := (.node 8 128 [(5,(.node 18 288 [(7,.cut),(17,(.node 18 288 []))])),(7,(.node 18 288 [(13,(.node 18 288 [(17,(.node 18 288 []))])),(17,(.node 18 288 []))]))])
set_option maxHeartbeats 0 in
theorem good14 : sharpCheck [([7, 5, 11, 43, 257, 31, 61],8)] 64 [11, 43, 257, 31, 61] 3 tree14 = true := by decide +kernel

end
end FiveFixed3.Kernel
