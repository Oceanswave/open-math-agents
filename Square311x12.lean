import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x12 := (r311.triple.rs.drop 12).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x12 : slope311x12.any (checkSlope r311.D)=false := by decide +kernel
def slope311x13 := (r311.triple.rs.drop 13).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x13 : slope311x13.any (checkSlope r311.D)=false := by decide +kernel
def slope311x14 := (r311.triple.rs.drop 14).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x14 : slope311x14.any (checkSlope r311.D)=false := by decide +kernel
def slope311x15 := (r311.triple.rs.drop 15).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x15 : slope311x15.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
