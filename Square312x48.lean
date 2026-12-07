import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x48 := (r312.triple.rs.drop 48).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x48 : slope312x48.any (checkSlope r312.D)=false := by decide +kernel
def slope312x49 := (r312.triple.rs.drop 49).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x49 : slope312x49.any (checkSlope r312.D)=false := by decide +kernel
def slope312x50 := (r312.triple.rs.drop 50).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x50 : slope312x50.any (checkSlope r312.D)=false := by decide +kernel
def slope312x51 := (r312.triple.rs.drop 51).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x51 : slope312x51.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
