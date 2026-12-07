import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r120 : Row := ⟨u17,u137,u449⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass120 : r120.test=true := by decide +kernel
def r121 : Row := ⟨u17,u41,u1489⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass121 : r121.test=true := by decide +kernel
def r122 : Row := ⟨u17,u41,u1481⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass122 : r122.test=true := by decide +kernel
def r123 : Row := ⟨u17,u193,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass123 : r123.test=true := by decide +kernel
def r124 : Row := ⟨u41,u89,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass124 : r124.test=true := by decide +kernel
def r125 : Row := ⟨u41,u97,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass125 : r125.test=true := by decide +kernel
def r126 : Row := ⟨u17,u89,u673⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass126 : r126.test=true := by decide +kernel
def r127 : Row := ⟨u17,u233,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass127 : r127.test=true := by decide +kernel
def r128 : Row := ⟨u17,u97,u617⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass128 : r128.test=true := by decide +kernel
def r129 : Row := ⟨u41,u73,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass129 : r129.test=true := by decide +kernel
def rows120 : List Row := [r120,r121,r122,r123,r124,r125,r126,r127,r128,r129]
theorem all120 : ∀ d ∈ rows120.map Row.D, Goal d := listed (by simp [rows120,pass120,pass121,pass122,pass123,pass124,pass125,pass126,pass127,pass128,pass129])
end PowerfulEuclid.Cube
