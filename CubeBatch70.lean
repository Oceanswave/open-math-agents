import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r70 : Row := ⟨u17,u97,u761⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass70 : r70.test=true := by decide +kernel
def r71 : Row := ⟨u73,u89,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass71 : r71.test=true := by decide +kernel
def r72 : Row := ⟨u17,u73,u1009⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass72 : r72.test=true := by decide +kernel
def r73 : Row := ⟨u41,u97,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass73 : r73.test=true := by decide +kernel
def r74 : Row := ⟨u17,u233,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass74 : r74.test=true := by decide +kernel
def r75 : Row := ⟨u17,u41,u1777⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass75 : r75.test=true := by decide +kernel
def r76 : Row := ⟨u17,u113,u641⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass76 : r76.test=true := by decide +kernel
def r77 : Row := ⟨u41,u89,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass77 : r77.test=true := by decide +kernel
def r78 : Row := ⟨u17,u257,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass78 : r78.test=true := by decide +kernel
def r79 : Row := ⟨u41,u73,u409⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass79 : r79.test=true := by decide +kernel
def rows70 : List Row := [r70,r71,r72,r73,r74,r75,r76,r77,r78,r79]
theorem all70 : ∀ d ∈ rows70.map Row.D, Goal d := listed (by simp [rows70,pass70,pass71,pass72,pass73,pass74,pass75,pass76,pass77,pass78,pass79])
end PowerfulEuclid.Cube
