import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r30 : Row := ⟨u17,u89,u937⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass30 : r30.test=true := by decide +kernel
def r31 : Row := ⟨u17,u97,u857⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass31 : r31.test=true := by decide +kernel
def r32 : Row := ⟨u17,u41,u2017⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass32 : r32.test=true := by decide +kernel
def r33 : Row := ⟨u17,u89,u929⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass33 : r33.test=true := by decide +kernel
def r34 : Row := ⟨u41,u97,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass34 : r34.test=true := by decide +kernel
def r35 : Row := ⟨u17,u73,u1129⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass35 : r35.test=true := by decide +kernel
def r36 : Row := ⟨u17,u137,u601⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass36 : r36.test=true := by decide +kernel
def r37 : Row := ⟨u17,u233,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass37 : r37.test=true := by decide +kernel
def r38 : Row := ⟨u17,u41,u1993⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass38 : r38.test=true := by decide +kernel
def r39 : Row := ⟨u17,u137,u593⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass39 : r39.test=true := by decide +kernel
def rows30 : List Row := [r30,r31,r32,r33,r34,r35,r36,r37,r38,r39]
theorem all30 : ∀ d ∈ rows30.map Row.D, Goal d := listed (by simp [rows30,pass30,pass31,pass32,pass33,pass34,pass35,pass36,pass37,pass38,pass39])
end PowerfulEuclid.Cube
