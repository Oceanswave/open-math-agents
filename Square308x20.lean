import PrimitiveSquare
import DirectRow308
namespace PowerfulEuclid.Cube.Primitive
def slope308x20 := (r308.triple.rs.drop 20).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x20 : slope308x20.any (checkSlope r308.D)=false := by decide +kernel
def slope308x21 := (r308.triple.rs.drop 21).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x21 : slope308x21.any (checkSlope r308.D)=false := by decide +kernel
def slope308x22 := (r308.triple.rs.drop 22).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x22 : slope308x22.any (checkSlope r308.D)=false := by decide +kernel
def slope308x23 := (r308.triple.rs.drop 23).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear308x23 : slope308x23.any (checkSlope r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
