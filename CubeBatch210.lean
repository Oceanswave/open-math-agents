import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r210 : Row := ⟨u17,u97,u409⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass210 : r210.test=true := by decide +kernel
def r211 : Row := ⟨u17,u41,u953⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass211 : r211.test=true := by decide +kernel
def r212 : Row := ⟨u17,u97,u401⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass212 : r212.test=true := by decide +kernel
def r213 : Row := ⟨u17,u89,u433⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass213 : r213.test=true := by decide +kernel
def r214 : Row := ⟨u17,u137,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass214 : r214.test=true := by decide +kernel
def r215 : Row := ⟨u17,u41,u937⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass215 : r215.test=true := by decide +kernel
def r216 : Row := ⟨u17,u41,u929⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass216 : r216.test=true := by decide +kernel
def r217 : Row := ⟨u17,u113,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass217 : r217.test=true := by decide +kernel
def r218 : Row := ⟨u17,u73,u521⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass218 : r218.test=true := by decide +kernel
def r219 : Row := ⟨u41,u113,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass219 : r219.test=true := by decide +kernel
def rows210 : List Row := [r210,r211,r212,r213,r214,r215,r216,r217,r218,r219]
theorem all210 : ∀ d ∈ rows210.map Row.D, Goal d := listed (by simp [rows210,pass210,pass211,pass212,pass213,pass214,pass215,pass216,pass217,pass218,pass219])
end PowerfulEuclid.Cube
