import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x12 := (r312.triple.rs.drop 12).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x12 : slope312x12.any (checkSlope r312.D)=false := by decide +kernel
def slope312x13 := (r312.triple.rs.drop 13).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x13 : slope312x13.any (checkSlope r312.D)=false := by decide +kernel
def slope312x14 := (r312.triple.rs.drop 14).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x14 : slope312x14.any (checkSlope r312.D)=false := by decide +kernel
def slope312x15 := (r312.triple.rs.drop 15).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x15 : slope312x15.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
