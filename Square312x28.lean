import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x28 := (r312.triple.rs.drop 28).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x28 : slope312x28.any (checkSlope r312.D)=false := by decide +kernel
def slope312x29 := (r312.triple.rs.drop 29).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x29 : slope312x29.any (checkSlope r312.D)=false := by decide +kernel
def slope312x30 := (r312.triple.rs.drop 30).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x30 : slope312x30.any (checkSlope r312.D)=false := by decide +kernel
def slope312x31 := (r312.triple.rs.drop 31).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x31 : slope312x31.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
