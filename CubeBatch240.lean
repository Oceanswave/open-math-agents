import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r240 : Row := ⟨u17,u41,u761⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass240 : r240.test=true := by decide +kernel
def r241 : Row := ⟨u17,u97,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass241 : r241.test=true := by decide +kernel
def r242 : Row := ⟨u17,u89,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass242 : r242.test=true := by decide +kernel
def r243 : Row := ⟨u17,u73,u409⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass243 : r243.test=true := by decide +kernel
def r244 : Row := ⟨u41,u89,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass244 : r244.test=true := by decide +kernel
def r245 : Row := ⟨u17,u73,u401⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass245 : r245.test=true := by decide +kernel
def r246 : Row := ⟨u17,u113,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass246 : r246.test=true := by decide +kernel
def r247 : Row := ⟨u17,u89,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass247 : r247.test=true := by decide +kernel
def r248 : Row := ⟨u17,u41,u673⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass248 : r248.test=true := by decide +kernel
def r249 : Row := ⟨u17,u97,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass249 : r249.test=true := by decide +kernel
def rows240 : List Row := [r240,r241,r242,r243,r244,r245,r246,r247,r248,r249]
theorem all240 : ∀ d ∈ rows240.map Row.D, Goal d := listed (by simp [rows240,pass240,pass241,pass242,pass243,pass244,pass245,pass246,pass247,pass248,pass249])
end PowerfulEuclid.Cube
