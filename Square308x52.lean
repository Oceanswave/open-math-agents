import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x52 := (r308.triple.rs.drop 52).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x52 : slope308x52.any (checkSlope r308.D)=false := by decide +kernel
def slope308x53 := (r308.triple.rs.drop 53).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x53 : slope308x53.any (checkSlope r308.D)=false := by decide +kernel
def slope308x54 := (r308.triple.rs.drop 54).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x54 : slope308x54.any (checkSlope r308.D)=false := by decide +kernel
def slope308x55 := (r308.triple.rs.drop 55).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x55 : slope308x55.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
