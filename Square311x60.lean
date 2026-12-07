import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x60 := (r311.triple.rs.drop 60).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x60 : slope311x60.any (checkSlope r311.D)=false := by decide +kernel
def slope311x61 := (r311.triple.rs.drop 61).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x61 : slope311x61.any (checkSlope r311.D)=false := by decide +kernel
def slope311x62 := (r311.triple.rs.drop 62).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x62 : slope311x62.any (checkSlope r311.D)=false := by decide +kernel
def slope311x63 := (r311.triple.rs.drop 63).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x63 : slope311x63.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
