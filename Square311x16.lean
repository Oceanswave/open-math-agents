import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x16 := (r311.triple.rs.drop 16).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x16 : slope311x16.any (checkSlope r311.D)=false := by decide +kernel
def slope311x17 := (r311.triple.rs.drop 17).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x17 : slope311x17.any (checkSlope r311.D)=false := by decide +kernel
def slope311x18 := (r311.triple.rs.drop 18).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x18 : slope311x18.any (checkSlope r311.D)=false := by decide +kernel
def slope311x19 := (r311.triple.rs.drop 19).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x19 : slope311x19.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
