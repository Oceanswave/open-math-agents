import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x28 := (r311.triple.rs.drop 28).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x28 : slope311x28.any (checkSlope r311.D)=false := by decide +kernel
def slope311x29 := (r311.triple.rs.drop 29).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x29 : slope311x29.any (checkSlope r311.D)=false := by decide +kernel
def slope311x30 := (r311.triple.rs.drop 30).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x30 : slope311x30.any (checkSlope r311.D)=false := by decide +kernel
def slope311x31 := (r311.triple.rs.drop 31).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x31 : slope311x31.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
