import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r50 : Row := ⟨u41,u97,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass50 : r50.test=true := by decide +kernel
def r51 : Row := ⟨u17,u233,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass51 : r51.test=true := by decide +kernel
def r52 : Row := ⟨u17,u97,u809⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass52 : r52.test=true := by decide +kernel
def r53 : Row := ⟨u17,u41,u1913⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass53 : r53.test=true := by decide +kernel
def r54 : Row := ⟨u17,u89,u881⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass54 : r54.test=true := by decide +kernel
def r55 : Row := ⟨u17,u137,u569⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass55 : r55.test=true := by decide +kernel
def r56 : Row := ⟨u17,u41,u1889⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass56 : r56.test=true := by decide +kernel
def r57 : Row := ⟨u17,u193,u401⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass57 : r57.test=true := by decide +kernel
def r58 : Row := ⟨u41,u137,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass58 : r58.test=true := by decide +kernel
def r59 : Row := ⟨u17,u41,u1873⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass59 : r59.test=true := by decide +kernel
def rows50 : List Row := [r50,r51,r52,r53,r54,r55,r56,r57,r58,r59]
theorem all50 : ∀ d ∈ rows50.map Row.D, Goal d := listed (by simp [rows50,pass50,pass51,pass52,pass53,pass54,pass55,pass56,pass57,pass58,pass59])
end PowerfulEuclid.Cube
