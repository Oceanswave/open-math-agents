import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x4 := (r312.triple.rs.drop 4).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x4 : slope312x4.any (checkSlope r312.D)=false := by decide +kernel
def slope312x5 := (r312.triple.rs.drop 5).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x5 : slope312x5.any (checkSlope r312.D)=false := by decide +kernel
def slope312x6 := (r312.triple.rs.drop 6).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x6 : slope312x6.any (checkSlope r312.D)=false := by decide +kernel
def slope312x7 := (r312.triple.rs.drop 7).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x7 : slope312x7.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
