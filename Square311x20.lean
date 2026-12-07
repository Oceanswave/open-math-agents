import PrimitiveSquare
import DirectRow311
namespace PowerfulEuclid.Cube.Primitive
def slope311x20 := (r311.triple.rs.drop 20).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x20 : slope311x20.any (checkSlope r311.D)=false := by decide +kernel
def slope311x21 := (r311.triple.rs.drop 21).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x21 : slope311x21.any (checkSlope r311.D)=false := by decide +kernel
def slope311x22 := (r311.triple.rs.drop 22).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x22 : slope311x22.any (checkSlope r311.D)=false := by decide +kernel
def slope311x23 := (r311.triple.rs.drop 23).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear311x23 : slope311x23.any (checkSlope r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
