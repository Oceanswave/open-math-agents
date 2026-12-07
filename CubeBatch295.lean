import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r295 : Row := ⟨u17,u89,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass295 : r295.test=true := by decide +kernel
def r296 : Row := ⟨u17,u41,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass296 : r296.test=true := by decide +kernel
def r297 : Row := ⟨u17,u97,u113⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass297 : r297.test=true := by decide +kernel
def rows295 : List Row := [r295,r296,r297]
theorem all295 : ∀ d ∈ rows295.map Row.D, Goal d := listed (by simp [rows295,pass295,pass296,pass297])
end PowerfulEuclid.Cube
