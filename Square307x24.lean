import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x24 := (r307.triple.rs.drop 24).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x24 : slope307x24.any (checkSlope r307.D)=false := by decide +kernel
def slope307x25 := (r307.triple.rs.drop 25).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x25 : slope307x25.any (checkSlope r307.D)=false := by decide +kernel
def slope307x26 := (r307.triple.rs.drop 26).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x26 : slope307x26.any (checkSlope r307.D)=false := by decide +kernel
def slope307x27 := (r307.triple.rs.drop 27).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x27 : slope307x27.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
