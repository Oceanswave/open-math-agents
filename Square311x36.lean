import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x36 := (r311.triple.rs.drop 36).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x36 : slope311x36.any (checkSlope r311.D)=false := by decide +kernel
def slope311x37 := (r311.triple.rs.drop 37).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x37 : slope311x37.any (checkSlope r311.D)=false := by decide +kernel
def slope311x38 := (r311.triple.rs.drop 38).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x38 : slope311x38.any (checkSlope r311.D)=false := by decide +kernel
def slope311x39 := (r311.triple.rs.drop 39).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x39 : slope311x39.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
