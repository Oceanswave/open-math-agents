import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x4 := (r308.triple.rs.drop 4).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x4 : slope308x4.any (checkSlope r308.D)=false := by decide +kernel
def slope308x5 := (r308.triple.rs.drop 5).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x5 : slope308x5.any (checkSlope r308.D)=false := by decide +kernel
def slope308x6 := (r308.triple.rs.drop 6).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x6 : slope308x6.any (checkSlope r308.D)=false := by decide +kernel
def slope308x7 := (r308.triple.rs.drop 7).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x7 : slope308x7.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
