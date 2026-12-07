import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x20 := (r312.triple.rs.drop 20).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x20 : slope312x20.any (checkSlope r312.D)=false := by decide +kernel
def slope312x21 := (r312.triple.rs.drop 21).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x21 : slope312x21.any (checkSlope r312.D)=false := by decide +kernel
def slope312x22 := (r312.triple.rs.drop 22).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x22 : slope312x22.any (checkSlope r312.D)=false := by decide +kernel
def slope312x23 := (r312.triple.rs.drop 23).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x23 : slope312x23.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
