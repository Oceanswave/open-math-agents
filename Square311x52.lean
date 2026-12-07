import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x52 := (r311.triple.rs.drop 52).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x52 : slope311x52.any (checkSlope r311.D)=false := by decide +kernel
def slope311x53 := (r311.triple.rs.drop 53).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x53 : slope311x53.any (checkSlope r311.D)=false := by decide +kernel
def slope311x54 := (r311.triple.rs.drop 54).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x54 : slope311x54.any (checkSlope r311.D)=false := by decide +kernel
def slope311x55 := (r311.triple.rs.drop 55).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x55 : slope311x55.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
