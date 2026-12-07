import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x44 := (r312.triple.rs.drop 44).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x44 : slope312x44.any (checkSlope r312.D)=false := by decide +kernel
def slope312x45 := (r312.triple.rs.drop 45).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x45 : slope312x45.any (checkSlope r312.D)=false := by decide +kernel
def slope312x46 := (r312.triple.rs.drop 46).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x46 : slope312x46.any (checkSlope r312.D)=false := by decide +kernel
def slope312x47 := (r312.triple.rs.drop 47).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x47 : slope312x47.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
