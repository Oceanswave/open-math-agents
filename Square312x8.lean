import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x8 := (r312.triple.rs.drop 8).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x8 : slope312x8.any (checkSlope r312.D)=false := by decide +kernel
def slope312x9 := (r312.triple.rs.drop 9).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x9 : slope312x9.any (checkSlope r312.D)=false := by decide +kernel
def slope312x10 := (r312.triple.rs.drop 10).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x10 : slope312x10.any (checkSlope r312.D)=false := by decide +kernel
def slope312x11 := (r312.triple.rs.drop 11).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x11 : slope312x11.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
