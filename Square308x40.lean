import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x40 := (r308.triple.rs.drop 40).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x40 : slope308x40.any (checkSlope r308.D)=false := by decide +kernel
def slope308x41 := (r308.triple.rs.drop 41).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x41 : slope308x41.any (checkSlope r308.D)=false := by decide +kernel
def slope308x42 := (r308.triple.rs.drop 42).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x42 : slope308x42.any (checkSlope r308.D)=false := by decide +kernel
def slope308x43 := (r308.triple.rs.drop 43).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x43 : slope308x43.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
