import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r230 : Row := ⟨u17,u41,u809⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass230 : r230.test=true := by decide +kernel
def r231 : Row := ⟨u17,u137,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass231 : r231.test=true := by decide +kernel
def r232 : Row := ⟨u17,u73,u449⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass232 : r232.test=true := by decide +kernel
def r233 : Row := ⟨u17,u97,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass233 : r233.test=true := by decide +kernel
def r234 : Row := ⟨u41,u97,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass234 : r234.test=true := by decide +kernel
def r235 : Row := ⟨u17,u137,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass235 : r235.test=true := by decide +kernel
def r236 : Row := ⟨u17,u113,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass236 : r236.test=true := by decide +kernel
def r237 : Row := ⟨u17,u73,u433⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass237 : r237.test=true := by decide +kernel
def r238 : Row := ⟨u17,u41,u769⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass238 : r238.test=true := by decide +kernel
def r239 : Row := ⟨u17,u89,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass239 : r239.test=true := by decide +kernel
def rows230 : List Row := [r230,r231,r232,r233,r234,r235,r236,r237,r238,r239]
theorem all230 : ∀ d ∈ rows230.map Row.D, Goal d := listed (by simp [rows230,pass230,pass231,pass232,pass233,pass234,pass235,pass236,pass237,pass238,pass239])
end PowerfulEuclid.Cube
