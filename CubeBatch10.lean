import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r10 : Row := ⟨u17,u41,u2137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass10 : r10.test=true := by decide +kernel
def r11 : Row := ⟨u17,u41,u2129⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass11 : r11.test=true := by decide +kernel
def r12 : Row := ⟨u17,u73,u1193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass12 : r12.test=true := by decide +kernel
def r13 : Row := ⟨u17,u89,u977⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass13 : r13.test=true := by decide +kernel
def r14 : Row := ⟨u17,u113,u769⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass14 : r14.test=true := by decide +kernel
def r15 : Row := ⟨u17,u193,u449⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass15 : r15.test=true := by decide +kernel
def r16 : Row := ⟨u17,u41,u2113⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass16 : r16.test=true := by decide +kernel
def r17 : Row := ⟨u17,u257,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass17 : r17.test=true := by decide +kernel
def r18 : Row := ⟨u41,u89,u401⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass18 : r18.test=true := by decide +kernel
def r19 : Row := ⟨u17,u113,u761⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass19 : r19.test=true := by decide +kernel
def rows10 : List Row := [r10,r11,r12,r13,r14,r15,r16,r17,r18,r19]
theorem all10 : ∀ d ∈ rows10.map Row.D, Goal d := listed (by simp [rows10,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19])
end PowerfulEuclid.Cube
