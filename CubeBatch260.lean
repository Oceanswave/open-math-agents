import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r260 : Row := ⟨u17,u73,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass260 : r260.test=true := by decide +kernel
def r261 : Row := ⟨u17,u41,u593⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass261 : r261.test=true := by decide +kernel
def r262 : Row := ⟨u41,u89,u113⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass262 : r262.test=true := by decide +kernel
def r263 : Row := ⟨u41,u73,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass263 : r263.test=true := by decide +kernel
def r264 : Row := ⟨u17,u41,u577⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass264 : r264.test=true := by decide +kernel
def r265 : Row := ⟨u17,u97,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass265 : r265.test=true := by decide +kernel
def r266 : Row := ⟨u17,u41,u569⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass266 : r266.test=true := by decide +kernel
def r267 : Row := ⟨u17,u89,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass267 : r267.test=true := by decide +kernel
def r268 : Row := ⟨u17,u73,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass268 : r268.test=true := by decide +kernel
def r269 : Row := ⟨u17,u97,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass269 : r269.test=true := by decide +kernel
def rows260 : List Row := [r260,r261,r262,r263,r264,r265,r266,r267,r268,r269]
theorem all260 : ∀ d ∈ rows260.map Row.D, Goal d := listed (by simp [rows260,pass260,pass261,pass262,pass263,pass264,pass265,pass266,pass267,pass268,pass269])
end PowerfulEuclid.Cube
