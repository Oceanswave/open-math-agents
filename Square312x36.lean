import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x36 := (r312.triple.rs.drop 36).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x36 : slope312x36.any (checkSlope r312.D)=false := by decide +kernel
def slope312x37 := (r312.triple.rs.drop 37).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x37 : slope312x37.any (checkSlope r312.D)=false := by decide +kernel
def slope312x38 := (r312.triple.rs.drop 38).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x38 : slope312x38.any (checkSlope r312.D)=false := by decide +kernel
def slope312x39 := (r312.triple.rs.drop 39).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x39 : slope312x39.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
