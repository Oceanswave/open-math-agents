import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r280 : Row := ⟨u17,u41,u449⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass280 : r280.test=true := by decide +kernel
def r281 : Row := ⟨u17,u41,u433⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass281 : r281.test=true := by decide +kernel
def r282 : Row := ⟨u17,u73,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass282 : r282.test=true := by decide +kernel
def rows280 : List Row := [r280,r281,r282]
theorem all280 : ∀ d ∈ rows280.map Row.D, Goal d := listed (by simp [rows280,pass280,pass281,pass282])
end PowerfulEuclid.Cube
