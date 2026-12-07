import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x24 := (r311.triple.rs.drop 24).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x24 : slope311x24.any (checkSlope r311.D)=false := by decide +kernel
def slope311x25 := (r311.triple.rs.drop 25).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x25 : slope311x25.any (checkSlope r311.D)=false := by decide +kernel
def slope311x26 := (r311.triple.rs.drop 26).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x26 : slope311x26.any (checkSlope r311.D)=false := by decide +kernel
def slope311x27 := (r311.triple.rs.drop 27).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x27 : slope311x27.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
