import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r80 : Row := ⟨u17,u89,u809⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass80 : r80.test=true := by decide +kernel
def r81 : Row := ⟨u17,u41,u1753⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass81 : r81.test=true := by decide +kernel
def r82 : Row := ⟨u17,u137,u521⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass82 : r82.test=true := by decide +kernel
def r83 : Row := ⟨u17,u73,u977⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass83 : r83.test=true := by decide +kernel
def r84 : Row := ⟨u41,u73,u401⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass84 : r84.test=true := by decide +kernel
def r85 : Row := ⟨u17,u41,u1721⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass85 : r85.test=true := by decide +kernel
def r86 : Row := ⟨u41,u113,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass86 : r86.test=true := by decide +kernel
def r87 : Row := ⟨u17,u113,u617⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass87 : r87.test=true := by decide +kernel
def r88 : Row := ⟨u17,u41,u1697⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass88 : r88.test=true := by decide +kernel
def r89 : Row := ⟨u89,u97,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass89 : r89.test=true := by decide +kernel
def rows80 : List Row := [r80,r81,r82,r83,r84,r85,r86,r87,r88,r89]
theorem all80 : ∀ d ∈ rows80.map Row.D, Goal d := listed (by simp [rows80,pass80,pass81,pass82,pass83,pass84,pass85,pass86,pass87,pass88,pass89])
end PowerfulEuclid.Cube
