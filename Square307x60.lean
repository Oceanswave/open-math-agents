import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x60 := (r307.triple.rs.drop 60).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x60 : slope307x60.any (checkSlope r307.D)=false := by decide +kernel
def slope307x61 := (r307.triple.rs.drop 61).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x61 : slope307x61.any (checkSlope r307.D)=false := by decide +kernel
def slope307x62 := (r307.triple.rs.drop 62).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x62 : slope307x62.any (checkSlope r307.D)=false := by decide +kernel
def slope307x63 := (r307.triple.rs.drop 63).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x63 : slope307x63.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
