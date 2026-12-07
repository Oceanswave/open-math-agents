import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x48 := (r307.triple.rs.drop 48).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x48 : slope307x48.any (checkSlope r307.D)=false := by decide +kernel
def slope307x49 := (r307.triple.rs.drop 49).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x49 : slope307x49.any (checkSlope r307.D)=false := by decide +kernel
def slope307x50 := (r307.triple.rs.drop 50).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x50 : slope307x50.any (checkSlope r307.D)=false := by decide +kernel
def slope307x51 := (r307.triple.rs.drop 51).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x51 : slope307x51.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
