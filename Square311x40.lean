import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x40 := (r311.triple.rs.drop 40).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x40 : slope311x40.any (checkSlope r311.D)=false := by decide +kernel
def slope311x41 := (r311.triple.rs.drop 41).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x41 : slope311x41.any (checkSlope r311.D)=false := by decide +kernel
def slope311x42 := (r311.triple.rs.drop 42).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x42 : slope311x42.any (checkSlope r311.D)=false := by decide +kernel
def slope311x43 := (r311.triple.rs.drop 43).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x43 : slope311x43.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
