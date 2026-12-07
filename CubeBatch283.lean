import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r283 : Row := ⟨u17,u89,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass283 : r283.test=true := by decide +kernel
def r284 : Row := ⟨u41,u73,u97⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass284 : r284.test=true := by decide +kernel
def r285 : Row := ⟨u17,u73,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass285 : r285.test=true := by decide +kernel
def rows283 : List Row := [r283,r284,r285]
theorem all283 : ∀ d ∈ rows283.map Row.D, Goal d := listed (by simp [rows283,pass283,pass284,pass285])
end PowerfulEuclid.Cube
