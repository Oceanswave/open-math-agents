import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r130 : Row := ⟨u17,u137,u433⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass130 : r130.test=true := by decide +kernel
def r131 : Row := ⟨u17,u73,u809⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass131 : r131.test=true := by decide +kernel
def r132 : Row := ⟨u17,u113,u521⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass132 : r132.test=true := by decide +kernel
def r133 : Row := ⟨u17,u41,u1433⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass133 : r133.test=true := by decide +kernel
def r134 : Row := ⟨u17,u97,u601⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass134 : r134.test=true := by decide +kernel
def r135 : Row := ⟨u17,u41,u1409⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass135 : r135.test=true := by decide +kernel
def r136 : Row := ⟨u17,u97,u593⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass136 : r136.test=true := by decide +kernel
def r137 : Row := ⟨u89,u97,u113⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass137 : r137.test=true := by decide +kernel
def r138 : Row := ⟨u73,u97,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass138 : r138.test=true := by decide +kernel
def r139 : Row := ⟨u17,u89,u641⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass139 : r139.test=true := by decide +kernel
def rows130 : List Row := [r130,r131,r132,r133,r134,r135,r136,r137,r138,r139]
theorem all130 : ∀ d ∈ rows130.map Row.D, Goal d := listed (by simp [rows130,pass130,pass131,pass132,pass133,pass134,pass135,pass136,pass137,pass138,pass139])
end PowerfulEuclid.Cube
