import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r220 : Row := ⟨u73,u89,u97⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass220 : r220.test=true := by decide +kernel
def r221 : Row := ⟨u17,u89,u409⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass221 : r221.test=true := by decide +kernel
def r222 : Row := ⟨u17,u41,u881⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass222 : r222.test=true := by decide +kernel
def r223 : Row := ⟨u17,u89,u401⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass223 : r223.test=true := by decide +kernel
def r224 : Row := ⟨u17,u113,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass224 : r224.test=true := by decide +kernel
def r225 : Row := ⟨u17,u137,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass225 : r225.test=true := by decide +kernel
def r226 : Row := ⟨u17,u41,u857⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass226 : r226.test=true := by decide +kernel
def r227 : Row := ⟨u17,u97,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass227 : r227.test=true := by decide +kernel
def r228 : Row := ⟨u41,u73,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass228 : r228.test=true := by decide +kernel
def r229 : Row := ⟨u17,u73,u457⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass229 : r229.test=true := by decide +kernel
def rows220 : List Row := [r220,r221,r222,r223,r224,r225,r226,r227,r228,r229]
theorem all220 : ∀ d ∈ rows220.map Row.D, Goal d := listed (by simp [rows220,pass220,pass221,pass222,pass223,pass224,pass225,pass226,pass227,pass228,pass229])
end PowerfulEuclid.Cube
