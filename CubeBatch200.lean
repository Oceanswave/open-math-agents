import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r200 : Row := ⟨u17,u73,u577⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass200 : r200.test=true := by decide +kernel
def r201 : Row := ⟨u17,u97,u433⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass201 : r201.test=true := by decide +kernel
def r202 : Row := ⟨u17,u73,u569⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass202 : r202.test=true := by decide +kernel
def r203 : Row := ⟨u41,u89,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass203 : r203.test=true := by decide +kernel
def r204 : Row := ⟨u17,u41,u1009⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass204 : r204.test=true := by decide +kernel
def r205 : Row := ⟨u41,u73,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass205 : r205.test=true := by decide +kernel
def r206 : Row := ⟨u17,u89,u457⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass206 : r206.test=true := by decide +kernel
def r207 : Row := ⟨u17,u41,u977⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass207 : r207.test=true := by decide +kernel
def r208 : Row := ⟨u17,u89,u449⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass208 : r208.test=true := by decide +kernel
def r209 : Row := ⟨u17,u113,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass209 : r209.test=true := by decide +kernel
def rows200 : List Row := [r200,r201,r202,r203,r204,r205,r206,r207,r208,r209]
theorem all200 : ∀ d ∈ rows200.map Row.D, Goal d := listed (by simp [rows200,pass200,pass201,pass202,pass203,pass204,pass205,pass206,pass207,pass208,pass209])
end PowerfulEuclid.Cube
