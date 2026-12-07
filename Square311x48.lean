import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x48 := (r311.triple.rs.drop 48).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x48 : slope311x48.any (checkSlope r311.D)=false := by decide +kernel
def slope311x49 := (r311.triple.rs.drop 49).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x49 : slope311x49.any (checkSlope r311.D)=false := by decide +kernel
def slope311x50 := (r311.triple.rs.drop 50).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x50 : slope311x50.any (checkSlope r311.D)=false := by decide +kernel
def slope311x51 := (r311.triple.rs.drop 51).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x51 : slope311x51.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
