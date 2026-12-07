import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x16 := (r312.triple.rs.drop 16).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x16 : slope312x16.any (checkSlope r312.D)=false := by decide +kernel
def slope312x17 := (r312.triple.rs.drop 17).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x17 : slope312x17.any (checkSlope r312.D)=false := by decide +kernel
def slope312x18 := (r312.triple.rs.drop 18).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x18 : slope312x18.any (checkSlope r312.D)=false := by decide +kernel
def slope312x19 := (r312.triple.rs.drop 19).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x19 : slope312x19.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
