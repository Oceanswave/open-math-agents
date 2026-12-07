import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x36 := (r308.triple.rs.drop 36).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x36 : slope308x36.any (checkSlope r308.D)=false := by decide +kernel
def slope308x37 := (r308.triple.rs.drop 37).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x37 : slope308x37.any (checkSlope r308.D)=false := by decide +kernel
def slope308x38 := (r308.triple.rs.drop 38).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x38 : slope308x38.any (checkSlope r308.D)=false := by decide +kernel
def slope308x39 := (r308.triple.rs.drop 39).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x39 : slope308x39.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
