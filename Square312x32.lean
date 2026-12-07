import PrimitiveSquare
import DirectRow312
namespace PowerfulEuclid.Cube.Primitive
def slope312x32 := (r312.triple.rs.drop 32).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x32 : slope312x32.any (checkSlope r312.D)=false := by decide +kernel
def slope312x33 := (r312.triple.rs.drop 33).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x33 : slope312x33.any (checkSlope r312.D)=false := by decide +kernel
def slope312x34 := (r312.triple.rs.drop 34).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x34 : slope312x34.any (checkSlope r312.D)=false := by decide +kernel
def slope312x35 := (r312.triple.rs.drop 35).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear312x35 : slope312x35.any (checkSlope r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
