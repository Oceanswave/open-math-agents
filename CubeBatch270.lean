import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r270 : Row := ⟨u17,u113,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass270 : r270.test=true := by decide +kernel
def r271 : Row := ⟨u17,u89,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass271 : r271.test=true := by decide +kernel
def r272 : Row := ⟨u17,u41,u521⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass272 : r272.test=true := by decide +kernel
def r273 : Row := ⟨u41,u89,u97⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass273 : r273.test=true := by decide +kernel
def r274 : Row := ⟨u17,u89,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass274 : r274.test=true := by decide +kernel
def r275 : Row := ⟨u17,u73,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass275 : r275.test=true := by decide +kernel
def r276 : Row := ⟨u41,u73,u113⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass276 : r276.test=true := by decide +kernel
def r277 : Row := ⟨u17,u73,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass277 : r277.test=true := by decide +kernel
def r278 : Row := ⟨u17,u41,u457⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass278 : r278.test=true := by decide +kernel
def r279 : Row := ⟨u17,u97,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass279 : r279.test=true := by decide +kernel
def rows270 : List Row := [r270,r271,r272,r273,r274,r275,r276,r277,r278,r279]
theorem all270 : ∀ d ∈ rows270.map Row.D, Goal d := listed (by simp [rows270,pass270,pass271,pass272,pass273,pass274,pass275,pass276,pass277,pass278,pass279])
end PowerfulEuclid.Cube
