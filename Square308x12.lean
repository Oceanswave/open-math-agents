import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x12 := (r308.triple.rs.drop 12).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x12 : slope308x12.any (checkSlope r308.D)=false := by decide +kernel
def slope308x13 := (r308.triple.rs.drop 13).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x13 : slope308x13.any (checkSlope r308.D)=false := by decide +kernel
def slope308x14 := (r308.triple.rs.drop 14).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x14 : slope308x14.any (checkSlope r308.D)=false := by decide +kernel
def slope308x15 := (r308.triple.rs.drop 15).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x15 : slope308x15.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
