import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x24 := (r308.triple.rs.drop 24).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x24 : slope308x24.any (checkSlope r308.D)=false := by decide +kernel
def slope308x25 := (r308.triple.rs.drop 25).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x25 : slope308x25.any (checkSlope r308.D)=false := by decide +kernel
def slope308x26 := (r308.triple.rs.drop 26).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x26 : slope308x26.any (checkSlope r308.D)=false := by decide +kernel
def slope308x27 := (r308.triple.rs.drop 27).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x27 : slope308x27.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
