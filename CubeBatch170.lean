import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r170 : Row := ⟨u17,u193,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass170 : r170.test=true := by decide +kernel
def r171 : Row := ⟨u41,u73,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass171 : r171.test=true := by decide +kernel
def r172 : Row := ⟨u17,u41,u1201⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass172 : r172.test=true := by decide +kernel
def r173 : Row := ⟨u17,u73,u673⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass173 : r173.test=true := by decide +kernel
def r174 : Row := ⟨u17,u113,u433⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass174 : r174.test=true := by decide +kernel
def r175 : Row := ⟨u17,u41,u1193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass175 : r175.test=true := by decide +kernel
def r176 : Row := ⟨u17,u137,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass176 : r176.test=true := by decide +kernel
def r177 : Row := ⟨u17,u41,u1153⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass177 : r177.test=true := by decide +kernel
def r178 : Row := ⟨u73,u97,u113⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass178 : r178.test=true := by decide +kernel
def r179 : Row := ⟨u17,u73,u641⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass179 : r179.test=true := by decide +kernel
def rows170 : List Row := [r170,r171,r172,r173,r174,r175,r176,r177,r178,r179]
theorem all170 : ∀ d ∈ rows170.map Row.D, Goal d := listed (by simp [rows170,pass170,pass171,pass172,pass173,pass174,pass175,pass176,pass177,pass178,pass179])
end PowerfulEuclid.Cube
