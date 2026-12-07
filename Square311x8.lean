import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x8 := (r311.triple.rs.drop 8).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x8 : slope311x8.any (checkSlope r311.D)=false := by decide +kernel
def slope311x9 := (r311.triple.rs.drop 9).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x9 : slope311x9.any (checkSlope r311.D)=false := by decide +kernel
def slope311x10 := (r311.triple.rs.drop 10).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x10 : slope311x10.any (checkSlope r311.D)=false := by decide +kernel
def slope311x11 := (r311.triple.rs.drop 11).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x11 : slope311x11.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
