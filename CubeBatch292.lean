import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r292 : Row := ⟨u17,u41,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass292 : r292.test=true := by decide +kernel
def r293 : Row := ⟨u17,u97,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass293 : r293.test=true := by decide +kernel
def r294 : Row := ⟨u17,u41,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass294 : r294.test=true := by decide +kernel
def rows292 : List Row := [r292,r293,r294]
theorem all292 : ∀ d ∈ rows292.map Row.D, Goal d := listed (by simp [rows292,pass292,pass293,pass294])
end PowerfulEuclid.Cube
