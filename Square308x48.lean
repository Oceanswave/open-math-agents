import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x48 := (r308.triple.rs.drop 48).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x48 : slope308x48.any (checkSlope r308.D)=false := by decide +kernel
def slope308x49 := (r308.triple.rs.drop 49).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x49 : slope308x49.any (checkSlope r308.D)=false := by decide +kernel
def slope308x50 := (r308.triple.rs.drop 50).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x50 : slope308x50.any (checkSlope r308.D)=false := by decide +kernel
def slope308x51 := (r308.triple.rs.drop 51).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x51 : slope308x51.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
