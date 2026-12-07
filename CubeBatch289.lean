import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r289 : Row := ⟨u17,u113,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass289 : r289.test=true := by decide +kernel
def r290 : Row := ⟨u17,u41,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass290 : r290.test=true := by decide +kernel
def r291 : Row := ⟨u17,u73,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass291 : r291.test=true := by decide +kernel
def rows289 : List Row := [r289,r290,r291]
theorem all289 : ∀ d ∈ rows289.map Row.D, Goal d := listed (by simp [rows289,pass289,pass290,pass291])
end PowerfulEuclid.Cube
