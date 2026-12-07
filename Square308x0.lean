import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x0 := (r308.triple.rs.drop 0).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x0 : slope308x0.any (checkSlope r308.D)=false := by decide +kernel
def slope308x1 := (r308.triple.rs.drop 1).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x1 : slope308x1.any (checkSlope r308.D)=false := by decide +kernel
def slope308x2 := (r308.triple.rs.drop 2).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x2 : slope308x2.any (checkSlope r308.D)=false := by decide +kernel
def slope308x3 := (r308.triple.rs.drop 3).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x3 : slope308x3.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
