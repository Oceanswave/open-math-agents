import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r250 : Row := ⟨u17,u113,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass250 : r250.test=true := by decide +kernel
def r251 : Row := ⟨u17,u137,u193⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass251 : r251.test=true := by decide +kernel
def r252 : Row := ⟨u41,u97,u113⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass252 : r252.test=true := by decide +kernel
def r253 : Row := ⟨u17,u113,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass253 : r253.test=true := by decide +kernel
def r254 : Row := ⟨u17,u41,u641⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass254 : r254.test=true := by decide +kernel
def r255 : Row := ⟨u17,u73,u353⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass255 : r255.test=true := by decide +kernel
def r256 : Row := ⟨u17,u41,u617⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass256 : r256.test=true := by decide +kernel
def r257 : Row := ⟨u17,u89,u281⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass257 : r257.test=true := by decide +kernel
def r258 : Row := ⟨u17,u97,u257⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass258 : r258.test=true := by decide +kernel
def r259 : Row := ⟨u17,u41,u601⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass259 : r259.test=true := by decide +kernel
def rows250 : List Row := [r250,r251,r252,r253,r254,r255,r256,r257,r258,r259]
theorem all250 : ∀ d ∈ rows250.map Row.D, Goal d := listed (by simp [rows250,pass250,pass251,pass252,pass253,pass254,pass255,pass256,pass257,pass258,pass259])
end PowerfulEuclid.Cube
