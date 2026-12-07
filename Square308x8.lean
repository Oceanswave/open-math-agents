import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x8 := (r308.triple.rs.drop 8).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x8 : slope308x8.any (checkSlope r308.D)=false := by decide +kernel
def slope308x9 := (r308.triple.rs.drop 9).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x9 : slope308x9.any (checkSlope r308.D)=false := by decide +kernel
def slope308x10 := (r308.triple.rs.drop 10).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x10 : slope308x10.any (checkSlope r308.D)=false := by decide +kernel
def slope308x11 := (r308.triple.rs.drop 11).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x11 : slope308x11.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
