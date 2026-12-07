import JumpLimbs
namespace MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def word542458To542636 : Word := ⟨0x4d3f8f7af8cb8d1e06c621519,0x2788d4f3d1acb7307e44602e8b,0x418f9e0a853017d0cb8f0c1dd,0x218d99ca63a82007c4d784e100,0x3fc1c6a8bf5686518a4f5adb3bd303f133c7d44ec5d41,0x400000000000000000000000000000000000000000000⟩
theorem valid542458To542636 : word542458To542636.Valid := computed (depth:=12) (n:=178) (k:=0x3fc1c6a8bf5686518a4f5adb3bd303f133c7d44ec5d41) (by decide +kernel)
end MinkowskiSeparation.Jump
