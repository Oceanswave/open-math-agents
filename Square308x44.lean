import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x44 := (r308.triple.rs.drop 44).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x44 : slope308x44.any (checkSlope r308.D)=false := by decide +kernel
def slope308x45 := (r308.triple.rs.drop 45).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x45 : slope308x45.any (checkSlope r308.D)=false := by decide +kernel
def slope308x46 := (r308.triple.rs.drop 46).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x46 : slope308x46.any (checkSlope r308.D)=false := by decide +kernel
def slope308x47 := (r308.triple.rs.drop 47).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x47 : slope308x47.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
