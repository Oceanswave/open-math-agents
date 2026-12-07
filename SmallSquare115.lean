import PrimitiveSquare
import CubeRoots
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
def v220 : Row := ⟨u73,u89,u97⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq220 : SquareGoal v220.D := checked _ (by decide +kernel)
def v221 : Row := ⟨u17,u89,u409⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq221 : SquareGoal v221.D := checked _ (by decide +kernel)
def v226 : Row := ⟨u17,u41,u857⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq226 : SquareGoal v226.D := checked _ (by decide +kernel)
def v227 : Row := ⟨u17,u97,u353⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq227 : SquareGoal v227.D := checked _ (by decide +kernel)
def v228 : Row := ⟨u41,u73,u193⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq228 : SquareGoal v228.D := checked _ (by decide +kernel)
end PowerfulEuclid.Cube.Primitive
