import PrimitiveSquare
import CubeRoots
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
def v23 : Row := ⟨u41,u113,u313⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq23 : SquareGoal v23.D := checked _ (by decide +kernel)
def v24 : Row := ⟨u17,u241,u353⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq24 : SquareGoal v24.D := checked _ (by decide +kernel)
def v25 : Row := ⟨u41,u137,u257⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq25 : SquareGoal v25.D := checked _ (by decide +kernel)
def v26 : Row := ⟨u17,u89,u953⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq26 : SquareGoal v26.D := checked _ (by decide +kernel)
def v27 : Row := ⟨u17,u137,u617⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq27 : SquareGoal v27.D := checked _ (by decide +kernel)
end PowerfulEuclid.Cube.Primitive
