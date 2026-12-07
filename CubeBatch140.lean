import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r140 : Row := ⟨u41,u97,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass140 : r140.test=true := by decide +kernel
def r141 : Row := ⟨u17,u233,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass141 : r141.test=true := by decide +kernel
def r142 : Row := ⟨u17,u73,u769⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass142 : r142.test=true := by decide +kernel
def r143 : Row := ⟨u17,u137,u409⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass143 : r143.test=true := by decide +kernel
def r144 : Row := ⟨u17,u97,u577⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass144 : r144.test=true := by decide +kernel
def r145 : Row := ⟨u17,u41,u1361⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass145 : r145.test=true := by decide +kernel
def r146 : Row := ⟨u17,u73,u761⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass146 : r146.test=true := by decide +kernel
def r147 : Row := ⟨u17,u97,u569⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass147 : r147.test=true := by decide +kernel
def r148 : Row := ⟨u41,u89,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass148 : r148.test=true := by decide +kernel
def r149 : Row := ⟨u41,u73,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass149 : r149.test=true := by decide +kernel
def rows140 : List Row := [r140,r141,r142,r143,r144,r145,r146,r147,r148,r149]
theorem all140 : ∀ d ∈ rows140.map Row.D, Goal d := listed (by simp [rows140,pass140,pass141,pass142,pass143,pass144,pass145,pass146,pass147,pass148,pass149])
end PowerfulEuclid.Cube
