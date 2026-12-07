import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x52 := (r312.triple.rs.drop 52).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x52 : slope312x52.any (checkSlope r312.D)=false := by decide +kernel
def slope312x53 := (r312.triple.rs.drop 53).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x53 : slope312x53.any (checkSlope r312.D)=false := by decide +kernel
def slope312x54 := (r312.triple.rs.drop 54).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x54 : slope312x54.any (checkSlope r312.D)=false := by decide +kernel
def slope312x55 := (r312.triple.rs.drop 55).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x55 : slope312x55.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
