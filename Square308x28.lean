import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x28 := (r308.triple.rs.drop 28).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x28 : slope308x28.any (checkSlope r308.D)=false := by decide +kernel
def slope308x29 := (r308.triple.rs.drop 29).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x29 : slope308x29.any (checkSlope r308.D)=false := by decide +kernel
def slope308x30 := (r308.triple.rs.drop 30).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x30 : slope308x30.any (checkSlope r308.D)=false := by decide +kernel
def slope308x31 := (r308.triple.rs.drop 31).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x31 : slope308x31.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
