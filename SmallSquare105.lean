import PrimitiveSquare
import CubeRoots
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
def v203 : Row := ⟨u41,u89,u193⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq203 : SquareGoal v203.D := checked _ (by decide +kernel)
def v206 : Row := ⟨u17,u89,u457⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq206 : SquareGoal v206.D := checked _ (by decide +kernel)
def v209 : Row := ⟨u17,u113,u353⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq209 : SquareGoal v209.D := checked _ (by decide +kernel)
def v211 : Row := ⟨u17,u41,u953⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq211 : SquareGoal v211.D := checked _ (by decide +kernel)
def v212 : Row := ⟨u17,u97,u401⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq212 : SquareGoal v212.D := checked _ (by decide +kernel)
end PowerfulEuclid.Cube.Primitive
