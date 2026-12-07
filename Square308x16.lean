import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x16 := (r308.triple.rs.drop 16).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x16 : slope308x16.any (checkSlope r308.D)=false := by decide +kernel
def slope308x17 := (r308.triple.rs.drop 17).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x17 : slope308x17.any (checkSlope r308.D)=false := by decide +kernel
def slope308x18 := (r308.triple.rs.drop 18).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x18 : slope308x18.any (checkSlope r308.D)=false := by decide +kernel
def slope308x19 := (r308.triple.rs.drop 19).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x19 : slope308x19.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
