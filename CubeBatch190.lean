import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r190 : Row := ⟨u17,u193,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass190 : r190.test=true := by decide +kernel
def r191 : Row := ⟨u17,u97,u457⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass191 : r191.test=true := by decide +kernel
def r192 : Row := ⟨u17,u73,u601⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass192 : r192.test=true := by decide +kernel
def r193 : Row := ⟨u17,u97,u449⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass193 : r193.test=true := by decide +kernel
def r194 : Row := ⟨u17,u73,u593⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass194 : r194.test=true := by decide +kernel
def r195 : Row := ⟨u73,u89,u113⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass195 : r195.test=true := by decide +kernel
def r196 : Row := ⟨u17,u41,u1049⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass196 : r196.test=true := by decide +kernel
def r197 : Row := ⟨u17,u137,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass197 : r197.test=true := by decide +kernel
def r198 : Row := ⟨u41,u73,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass198 : r198.test=true := by decide +kernel
def r199 : Row := ⟨u17,u41,u1033⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass199 : r199.test=true := by decide +kernel
def rows190 : List Row := [r190,r191,r192,r193,r194,r195,r196,r197,r198,r199]
theorem all190 : ∀ d ∈ rows190.map Row.D, Goal d := listed (by simp [rows190,pass190,pass191,pass192,pass193,pass194,pass195,pass196,pass197,pass198,pass199])
end PowerfulEuclid.Cube
