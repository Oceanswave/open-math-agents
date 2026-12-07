import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r100 : Row := ⟨u17,u113,u593⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass100 : r100.test=true := by decide +kernel
def r101 : Row := ⟨u73,u113,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass101 : r101.test=true := by decide +kernel
def r102 : Row := ⟨u17,u41,u1609⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass102 : r102.test=true := by decide +kernel
def r103 : Row := ⟨u41,u97,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass103 : r103.test=true := by decide +kernel
def r104 : Row := ⟨u41,u113,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass104 : r104.test=true := by decide +kernel
def r105 : Row := ⟨u17,u41,u1601⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass105 : r105.test=true := by decide +kernel
def r106 : Row := ⟨u17,u233,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass106 : r106.test=true := by decide +kernel
def r107 : Row := ⟨u17,u97,u673⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass107 : r107.test=true := by decide +kernel
def r108 : Row := ⟨u17,u113,u577⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass108 : r108.test=true := by decide +kernel
def r109 : Row := ⟨u17,u193,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass109 : r109.test=true := by decide +kernel
def rows100 : List Row := [r100,r101,r102,r103,r104,r105,r106,r107,r108,r109]
theorem all100 : ∀ d ∈ rows100.map Row.D, Goal d := listed (by simp [rows100,pass100,pass101,pass102,pass103,pass104,pass105,pass106,pass107,pass108,pass109])
end PowerfulEuclid.Cube
