import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x24 := (r312.triple.rs.drop 24).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x24 : slope312x24.any (checkSlope r312.D)=false := by decide +kernel
def slope312x25 := (r312.triple.rs.drop 25).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x25 : slope312x25.any (checkSlope r312.D)=false := by decide +kernel
def slope312x26 := (r312.triple.rs.drop 26).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x26 : slope312x26.any (checkSlope r312.D)=false := by decide +kernel
def slope312x27 := (r312.triple.rs.drop 27).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x27 : slope312x27.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
