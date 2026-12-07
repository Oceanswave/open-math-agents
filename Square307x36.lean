import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x36 := (r307.triple.rs.drop 36).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x36 : slope307x36.any (checkSlope r307.D)=false := by decide +kernel
def slope307x37 := (r307.triple.rs.drop 37).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x37 : slope307x37.any (checkSlope r307.D)=false := by decide +kernel
def slope307x38 := (r307.triple.rs.drop 38).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x38 : slope307x38.any (checkSlope r307.D)=false := by decide +kernel
def slope307x39 := (r307.triple.rs.drop 39).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x39 : slope307x39.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
