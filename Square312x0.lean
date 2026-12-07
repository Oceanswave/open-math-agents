import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x0 := (r312.triple.rs.drop 0).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x0 : slope312x0.any (checkSlope r312.D)=false := by decide +kernel
def slope312x1 := (r312.triple.rs.drop 1).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x1 : slope312x1.any (checkSlope r312.D)=false := by decide +kernel
def slope312x2 := (r312.triple.rs.drop 2).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x2 : slope312x2.any (checkSlope r312.D)=false := by decide +kernel
def slope312x3 := (r312.triple.rs.drop 3).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x3 : slope312x3.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
