import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r40 : Row := ⟨u17,u241,u337⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass40 : r40.test=true := by decide +kernel
def r41 : Row := ⟨u89,u113,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass41 : r41.test=true := by decide +kernel
def r42 : Row := ⟨u41,u73,u457⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass42 : r42.test=true := by decide +kernel
def r43 : Row := ⟨u17,u257,u313⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass43 : r43.test=true := by decide +kernel
def r44 : Row := ⟨u73,u97,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass44 : r44.test=true := by decide +kernel
def r45 : Row := ⟨u17,u73,u1097⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass45 : r45.test=true := by decide +kernel
def r46 : Row := ⟨u41,u137,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass46 : r46.test=true := by decide +kernel
def r47 : Row := ⟨u41,u73,u449⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass47 : r47.test=true := by decide +kernel
def r48 : Row := ⟨u17,u137,u577⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass48 : r48.test=true := by decide +kernel
def r49 : Row := ⟨u17,u193,u409⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass49 : r49.test=true := by decide +kernel
def rows40 : List Row := [r40,r41,r42,r43,r44,r45,r46,r47,r48,r49]
theorem all40 : ∀ d ∈ rows40.map Row.D, Goal d := listed (by simp [rows40,pass40,pass41,pass42,pass43,pass44,pass45,pass46,pass47,pass48,pass49])
end PowerfulEuclid.Cube
