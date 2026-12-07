import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r286 : Row := ⟨u17,u41,u409⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass286 : r286.test=true := by decide +kernel
def r287 : Row := ⟨u17,u41,u401⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass287 : r287.test=true := by decide +kernel
def r288 : Row := ⟨u41,u73,u89⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass288 : r288.test=true := by decide +kernel
def rows286 : List Row := [r286,r287,r288]
theorem all286 : ∀ d ∈ rows286.map Row.D, Goal d := listed (by simp [rows286,pass286,pass287,pass288])
end PowerfulEuclid.Cube
