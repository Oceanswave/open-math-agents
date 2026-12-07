import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r60 : Row := ⟨u41,u113,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass60 : r60.test=true := by decide +kernel
def r61 : Row := ⟨u17,u73,u1049⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass61 : r61.test=true := by decide +kernel
def r62 : Row := ⟨u17,u89,u857⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass62 : r62.test=true := by decide +kernel
def r63 : Row := ⟨u41,u73,u433⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass63 : r63.test=true := by decide +kernel
def r64 : Row := ⟨u17,u113,u673⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass64 : r64.test=true := by decide +kernel
def r65 : Row := ⟨u41,u89,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass65 : r65.test=true := by decide +kernel
def r66 : Row := ⟨u17,u241,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass66 : r66.test=true := by decide +kernel
def r67 : Row := ⟨u17,u73,u1033⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass67 : r67.test=true := by decide +kernel
def r68 : Row := ⟨u17,u97,u769⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass68 : r68.test=true := by decide +kernel
def r69 : Row := ⟨u17,u41,u1801⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass69 : r69.test=true := by decide +kernel
def rows60 : List Row := [r60,r61,r62,r63,r64,r65,r66,r67,r68,r69]
theorem all60 : ∀ d ∈ rows60.map Row.D, Goal d := listed (by simp [rows60,pass60,pass61,pass62,pass63,pass64,pass65,pass66,pass67,pass68,pass69])
end PowerfulEuclid.Cube
