import PrimitiveSquare
import CubeRoots
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
def v102 : Row := ⟨u17,u41,u1609⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq102 : SquareGoal v102.D := checked _ (by decide +kernel)
def v103 : Row := ⟨u41,u97,u281⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq103 : SquareGoal v103.D := checked _ (by decide +kernel)
def v106 : Row := ⟨u17,u233,u281⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq106 : SquareGoal v106.D := checked _ (by decide +kernel)
def v107 : Row := ⟨u17,u97,u673⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq107 : SquareGoal v107.D := checked _ (by decide +kernel)
def v108 : Row := ⟨u17,u113,u577⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq108 : SquareGoal v108.D := checked _ (by decide +kernel)
end PowerfulEuclid.Cube.Primitive
