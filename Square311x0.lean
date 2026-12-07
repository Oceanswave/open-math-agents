import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x0 := (r311.triple.rs.drop 0).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x0 : slope311x0.any (checkSlope r311.D)=false := by decide +kernel
def slope311x1 := (r311.triple.rs.drop 1).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x1 : slope311x1.any (checkSlope r311.D)=false := by decide +kernel
def slope311x2 := (r311.triple.rs.drop 2).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x2 : slope311x2.any (checkSlope r311.D)=false := by decide +kernel
def slope311x3 := (r311.triple.rs.drop 3).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x3 : slope311x3.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
