import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r180 : Row := ⟨u17,u193,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass180 : r180.test=true := by decide +kernel
def r181 : Row := ⟨u17,u89,u521⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass181 : r181.test=true := by decide +kernel
def r182 : Row := ⟨u17,u41,u1129⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass182 : r182.test=true := by decide +kernel
def r183 : Row := ⟨u17,u113,u409⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass183 : r183.test=true := by decide +kernel
def r184 : Row := ⟨u17,u137,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass184 : r184.test=true := by decide +kernel
def r185 : Row := ⟨u17,u113,u401⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass185 : r185.test=true := by decide +kernel
def r186 : Row := ⟨u41,u73,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass186 : r186.test=true := by decide +kernel
def r187 : Row := ⟨u41,u97,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass187 : r187.test=true := by decide +kernel
def r188 : Row := ⟨u17,u73,u617⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass188 : r188.test=true := by decide +kernel
def r189 : Row := ⟨u17,u41,u1097⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass189 : r189.test=true := by decide +kernel
def rows180 : List Row := [r180,r181,r182,r183,r184,r185,r186,r187,r188,r189]
theorem all180 : ∀ d ∈ rows180.map Row.D, Goal d := listed (by simp [rows180,pass180,pass181,pass182,pass183,pass184,pass185,pass186,pass187,pass188,pass189])
end PowerfulEuclid.Cube
