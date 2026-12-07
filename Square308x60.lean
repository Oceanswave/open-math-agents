import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x60 := (r308.triple.rs.drop 60).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x60 : slope308x60.any (checkSlope r308.D)=false := by decide +kernel
def slope308x61 := (r308.triple.rs.drop 61).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x61 : slope308x61.any (checkSlope r308.D)=false := by decide +kernel
def slope308x62 := (r308.triple.rs.drop 62).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x62 : slope308x62.any (checkSlope r308.D)=false := by decide +kernel
def slope308x63 := (r308.triple.rs.drop 63).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x63 : slope308x63.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
