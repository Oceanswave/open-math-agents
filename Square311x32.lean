import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x32 := (r311.triple.rs.drop 32).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x32 : slope311x32.any (checkSlope r311.D)=false := by decide +kernel
def slope311x33 := (r311.triple.rs.drop 33).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x33 : slope311x33.any (checkSlope r311.D)=false := by decide +kernel
def slope311x34 := (r311.triple.rs.drop 34).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x34 : slope311x34.any (checkSlope r311.D)=false := by decide +kernel
def slope311x35 := (r311.triple.rs.drop 35).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x35 : slope311x35.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
