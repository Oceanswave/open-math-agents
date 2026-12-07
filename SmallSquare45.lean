import PrimitiveSquare
import CubeRoots
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
def v84 : Row := ⟨u41,u73,u401⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq84 : SquareGoal v84.D := checked _ (by decide +kernel)
def v85 : Row := ⟨u17,u41,u1721⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq85 : SquareGoal v85.D := checked _ (by decide +kernel)
def v89 : Row := ⟨u89,u97,u137⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq89 : SquareGoal v89.D := checked _ (by decide +kernel)
def v90 : Row := ⟨u17,u73,u953⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq90 : SquareGoal v90.D := checked _ (by decide +kernel)
def v92 : Row := ⟨u17,u73,u937⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem sq92 : SquareGoal v92.D := checked _ (by decide +kernel)
end PowerfulEuclid.Cube.Primitive
