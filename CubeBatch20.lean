import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r20 : Row := ⟨u17,u41,u2089⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass20 : r20.test=true := by decide +kernel
def r21 : Row := ⟨u17,u97,u881⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass21 : r21.test=true := by decide +kernel
def r22 : Row := ⟨u17,u41,u2081⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass22 : r22.test=true := by decide +kernel
def r23 : Row := ⟨u41,u113,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass23 : r23.test=true := by decide +kernel
def r24 : Row := ⟨u17,u241,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass24 : r24.test=true := by decide +kernel
def r25 : Row := ⟨u41,u137,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass25 : r25.test=true := by decide +kernel
def r26 : Row := ⟨u17,u89,u953⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass26 : r26.test=true := by decide +kernel
def r27 : Row := ⟨u17,u137,u617⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass27 : r27.test=true := by decide +kernel
def r28 : Row := ⟨u17,u73,u1153⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass28 : r28.test=true := by decide +kernel
def r29 : Row := ⟨u17,u193,u433⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass29 : r29.test=true := by decide +kernel
def rows20 : List Row := [r20,r21,r22,r23,r24,r25,r26,r27,r28,r29]
theorem all20 : ∀ d ∈ rows20.map Row.D, Goal d := listed (by simp [rows20,pass20,pass21,pass22,pass23,pass24,pass25,pass26,pass27,pass28,pass29])
end PowerfulEuclid.Cube
