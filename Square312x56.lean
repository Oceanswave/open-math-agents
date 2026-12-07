import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x56 := (r312.triple.rs.drop 56).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x56 : slope312x56.any (checkSlope r312.D)=false := by decide +kernel
def slope312x57 := (r312.triple.rs.drop 57).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x57 : slope312x57.any (checkSlope r312.D)=false := by decide +kernel
def slope312x58 := (r312.triple.rs.drop 58).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x58 : slope312x58.any (checkSlope r312.D)=false := by decide +kernel
def slope312x59 := (r312.triple.rs.drop 59).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x59 : slope312x59.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
