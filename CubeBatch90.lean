import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r90 : Row := ⟨u17,u73,u953⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass90 : r90.test=true := by decide +kernel
def r91 : Row := ⟨u17,u89,u769⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass91 : r91.test=true := by decide +kernel
def r92 : Row := ⟨u17,u73,u937⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass92 : r92.test=true := by decide +kernel
def r93 : Row := ⟨u17,u193,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass93 : r93.test=true := by decide +kernel
def r94 : Row := ⟨u17,u41,u1657⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass94 : r94.test=true := by decide +kernel
def r95 : Row := ⟨u17,u113,u601⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass95 : r95.test=true := by decide +kernel
def r96 : Row := ⟨u17,u73,u929⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass96 : r96.test=true := by decide +kernel
def r97 : Row := ⟨u17,u89,u761⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass97 : r97.test=true := by decide +kernel
def r98 : Row := ⟨u17,u241,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass98 : r98.test=true := by decide +kernel
def r99 : Row := ⟨u41,u89,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass99 : r99.test=true := by decide +kernel
def rows90 : List Row := [r90,r91,r92,r93,r94,r95,r96,r97,r98,r99]
theorem all90 : ∀ d ∈ rows90.map Row.D, Goal d := listed (by simp [rows90,pass90,pass91,pass92,pass93,pass94,pass95,pass96,pass97,pass98,pass99])
end PowerfulEuclid.Cube
