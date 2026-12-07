import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x56 := (r308.triple.rs.drop 56).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x56 : slope308x56.any (checkSlope r308.D)=false := by decide +kernel
def slope308x57 := (r308.triple.rs.drop 57).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x57 : slope308x57.any (checkSlope r308.D)=false := by decide +kernel
def slope308x58 := (r308.triple.rs.drop 58).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x58 : slope308x58.any (checkSlope r308.D)=false := by decide +kernel
def slope308x59 := (r308.triple.rs.drop 59).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x59 : slope308x59.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
