import JumpLimbs
namespace MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def word722124To722246 : Word := ⟨0x69ab01cb200383ae1,0x82757b7906a6b3d64,0x80b498d19058ed65a,0x9ee6b6d8691fbc349,0x21de39bd1102fb7a2c023a5c910d65e,0x4000000000000000000000000000000⟩
theorem valid722124To722246 : word722124To722246.Valid := computed (depth:=12) (n:=122) (k:=0x21de39bd1102fb7a2c023a5c910d65e) (by decide +kernel)
end MinkowskiSeparation.Jump
