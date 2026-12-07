import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x4 := (r311.triple.rs.drop 4).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x4 : slope311x4.any (checkSlope r311.D)=false := by decide +kernel
def slope311x5 := (r311.triple.rs.drop 5).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x5 : slope311x5.any (checkSlope r311.D)=false := by decide +kernel
def slope311x6 := (r311.triple.rs.drop 6).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x6 : slope311x6.any (checkSlope r311.D)=false := by decide +kernel
def slope311x7 := (r311.triple.rs.drop 7).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x7 : slope311x7.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
