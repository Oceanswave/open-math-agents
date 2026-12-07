import PrimitiveSquare
import CubeRoots
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
def v256 : Row := ⟨u17,u41,u617⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq256 : SquareGoal v256.D := checked _ (by decide +kernel)
def v257 : Row := ⟨u17,u89,u281⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq257 : SquareGoal v257.D := checked _ (by decide +kernel)
def v258 : Row := ⟨u17,u97,u257⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq258 : SquareGoal v258.D := checked _ (by decide +kernel)
def v259 : Row := ⟨u17,u41,u601⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq259 : SquareGoal v259.D := checked _ (by decide +kernel)
def v262 : Row := ⟨u41,u89,u113⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq262 : SquareGoal v262.D := checked _ (by decide +kernel)
end PowerfulEuclid.Cube.Primitive
