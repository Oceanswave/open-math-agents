import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r110 : Row := ⟨u17,u73,u881⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass110 : r110.test=true := by decide +kernel
def r111 : Row := ⟨u17,u113,u569⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass111 : r111.test=true := by decide +kernel
def r112 : Row := ⟨u41,u137,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass112 : r112.test=true := by decide +kernel
def r113 : Row := ⟨u17,u41,u1553⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass113 : r113.test=true := by decide +kernel
def r114 : Row := ⟨u41,u113,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass114 : r114.test=true := by decide +kernel
def r115 : Row := ⟨u17,u137,u457⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass115 : r115.test=true := by decide +kernel
def r116 : Row := ⟨u17,u73,u857⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass116 : r116.test=true := by decide +kernel
def r117 : Row := ⟨u17,u97,u641⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass117 : r117.test=true := by decide +kernel
def r118 : Row := ⟨u41,u73,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass118 : r118.test=true := by decide +kernel
def r119 : Row := ⟨u17,u241,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass119 : r119.test=true := by decide +kernel
def rows110 : List Row := [r110,r111,r112,r113,r114,r115,r116,r117,r118,r119]
theorem all110 : ∀ d ∈ rows110.map Row.D, Goal d := listed (by simp [rows110,pass110,pass111,pass112,pass113,pass114,pass115,pass116,pass117,pass118,pass119])
end PowerfulEuclid.Cube
