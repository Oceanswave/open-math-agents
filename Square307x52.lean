import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x52 := (r307.triple.rs.drop 52).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x52 : slope307x52.any (checkSlope r307.D)=false := by decide +kernel
def slope307x53 := (r307.triple.rs.drop 53).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x53 : slope307x53.any (checkSlope r307.D)=false := by decide +kernel
def slope307x54 := (r307.triple.rs.drop 54).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x54 : slope307x54.any (checkSlope r307.D)=false := by decide +kernel
def slope307x55 := (r307.triple.rs.drop 55).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x55 : slope307x55.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
