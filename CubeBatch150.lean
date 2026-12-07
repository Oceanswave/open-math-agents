import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r150 : Row := ⟨u17,u137,u401⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass150 : r150.test=true := by decide +kernel
def r151 : Row := ⟨u17,u89,u617⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass151 : r151.test=true := by decide +kernel
def r152 : Row := ⟨u41,u97,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass152 : r152.test=true := by decide +kernel
def r153 : Row := ⟨u17,u193,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass153 : r153.test=true := by decide +kernel
def r154 : Row := ⟨u17,u41,u1321⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass154 : r154.test=true := by decide +kernel
def r155 : Row := ⟨u17,u89,u601⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass155 : r155.test=true := by decide +kernel
def r156 : Row := ⟨u17,u41,u1297⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass156 : r156.test=true := by decide +kernel
def r157 : Row := ⟨u17,u41,u1289⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass157 : r157.test=true := by decide +kernel
def r158 : Row := ⟨u17,u89,u593⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass158 : r158.test=true := by decide +kernel
def r159 : Row := ⟨u41,u113,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass159 : r159.test=true := by decide +kernel
def rows150 : List Row := [r150,r151,r152,r153,r154,r155,r156,r157,r158,r159]
theorem all150 : ∀ d ∈ rows150.map Row.D, Goal d := listed (by simp [rows150,pass150,pass151,pass152,pass153,pass154,pass155,pass156,pass157,pass158,pass159])
end PowerfulEuclid.Cube
