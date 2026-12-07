import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x32 := (r308.triple.rs.drop 32).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x32 : slope308x32.any (checkSlope r308.D)=false := by decide +kernel
def slope308x33 := (r308.triple.rs.drop 33).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x33 : slope308x33.any (checkSlope r308.D)=false := by decide +kernel
def slope308x34 := (r308.triple.rs.drop 34).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x34 : slope308x34.any (checkSlope r308.D)=false := by decide +kernel
def slope308x35 := (r308.triple.rs.drop 35).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x35 : slope308x35.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
