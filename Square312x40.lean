import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x40 := (r312.triple.rs.drop 40).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x40 : slope312x40.any (checkSlope r312.D)=false := by decide +kernel
def slope312x41 := (r312.triple.rs.drop 41).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x41 : slope312x41.any (checkSlope r312.D)=false := by decide +kernel
def slope312x42 := (r312.triple.rs.drop 42).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x42 : slope312x42.any (checkSlope r312.D)=false := by decide +kernel
def slope312x43 := (r312.triple.rs.drop 43).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x43 : slope312x43.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
