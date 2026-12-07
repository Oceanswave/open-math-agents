import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r0 : Row := ⟨u73,u89,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass0 : r0.test=true := by decide +kernel
def r1 : Row := ⟨u17,u73,u1217⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass1 : r1.test=true := by decide +kernel
def r2 : Row := ⟨u17,u41,u2161⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass2 : r2.test=true := by decide +kernel
def r3 : Row := ⟨u97,u113,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass3 : r3.test=true := by decide +kernel
def r4 : Row := ⟨u17,u41,u2153⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass4 : r4.test=true := by decide +kernel
def r5 : Row := ⟨u17,u193,u457⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass5 : r5.test=true := by decide +kernel
def r6 : Row := ⟨u17,u281,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass6 : r6.test=true := by decide +kernel
def r7 : Row := ⟨u17,u137,u641⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass7 : r7.test=true := by decide +kernel
def r8 : Row := ⟨u41,u89,u409⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass8 : r8.test=true := by decide +kernel
def r9 : Row := ⟨u17,u73,u1201⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass9 : r9.test=true := by decide +kernel
def rows0 : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9]
theorem all0 : ∀ d ∈ rows0.map Row.D, Goal d := listed (by simp [rows0,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9])
end PowerfulEuclid.Cube
