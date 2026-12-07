import RationalJumpBound
import GapPacket0To8192
namespace MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem capture8192 : Certified Strong.terminal:=⟨(show word0To8192.act root=Strong.terminal by decide +kernel) ▸ valid0To8192 root root_reach,first_cell⟩
end MinkowskiSeparation.Jump
