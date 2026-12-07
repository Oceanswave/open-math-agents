import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x60 := (r312.triple.rs.drop 60).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x60 : slope312x60.any (checkSlope r312.D)=false := by decide +kernel
def slope312x61 := (r312.triple.rs.drop 61).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x61 : slope312x61.any (checkSlope r312.D)=false := by decide +kernel
def slope312x62 := (r312.triple.rs.drop 62).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x62 : slope312x62.any (checkSlope r312.D)=false := by decide +kernel
def slope312x63 := (r312.triple.rs.drop 63).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x63 : slope312x63.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
