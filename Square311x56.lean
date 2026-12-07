import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x56 := (r311.triple.rs.drop 56).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x56 : slope311x56.any (checkSlope r311.D)=false := by decide +kernel
def slope311x57 := (r311.triple.rs.drop 57).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x57 : slope311x57.any (checkSlope r311.D)=false := by decide +kernel
def slope311x58 := (r311.triple.rs.drop 58).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x58 : slope311x58.any (checkSlope r311.D)=false := by decide +kernel
def slope311x59 := (r311.triple.rs.drop 59).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x59 : slope311x59.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
