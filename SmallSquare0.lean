import PrimitiveSquare
import CubeRoots
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
def v4 : Row := ⟨u17,u41,u2153⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq4 : SquareGoal v4.D := checked _ (by decide +kernel)
def v6 : Row := ⟨u17,u281,u313⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq6 : SquareGoal v6.D := checked _ (by decide +kernel)
def v10 : Row := ⟨u17,u41,u2137⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq10 : SquareGoal v10.D := checked _ (by decide +kernel)
def v12 : Row := ⟨u17,u73,u1193⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq12 : SquareGoal v12.D := checked _ (by decide +kernel)
def v14 : Row := ⟨u17,u113,u769⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq14 : SquareGoal v14.D := checked _ (by decide +kernel)
end PowerfulEuclid.Cube.Primitive
