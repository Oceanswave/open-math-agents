import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x44 := (r311.triple.rs.drop 44).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x44 : slope311x44.any (checkSlope r311.D)=false := by decide +kernel
def slope311x45 := (r311.triple.rs.drop 45).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x45 : slope311x45.any (checkSlope r311.D)=false := by decide +kernel
def slope311x46 := (r311.triple.rs.drop 46).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x46 : slope311x46.any (checkSlope r311.D)=false := by decide +kernel
def slope311x47 := (r311.triple.rs.drop 47).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x47 : slope311x47.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
