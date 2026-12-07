import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r160 : Row := ⟨u73,u89,u137⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass160 : r160.test=true := by decide +kernel
def r161 : Row := ⟨u41,u89,u241⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass161 : r161.test=true := by decide +kernel
def r162 : Row := ⟨u17,u113,u457⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass162 : r162.test=true := by decide +kernel
def r163 : Row := ⟨u17,u89,u577⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass163 : r163.test=true := by decide +kernel
def r164 : Row := ⟨u17,u41,u1249⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass164 : r164.test=true := by decide +kernel
def r165 : Row := ⟨u17,u113,u449⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass165 : r165.test=true := by decide +kernel
def r166 : Row := ⟨u17,u89,u569⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass166 : r166.test=true := by decide +kernel
def r167 : Row := ⟨u17,u97,u521⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass167 : r167.test=true := by decide +kernel
def r168 : Row := ⟨u41,u89,u233⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass168 : r168.test=true := by decide +kernel
def r169 : Row := ⟨u17,u41,u1217⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private def pass169 : r169.test=true := by decide +kernel
def rows160 : List Row := [r160,r161,r162,r163,r164,r165,r166,r167,r168,r169]
theorem all160 : ∀ d ∈ rows160.map Row.D, Goal d := listed (by simp [rows160,pass160,pass161,pass162,pass163,pass164,pass165,pass166,pass167,pass168,pass169])
end PowerfulEuclid.Cube
