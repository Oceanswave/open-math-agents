import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x40 := (r307.triple.rs.drop 40).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x40 : slope307x40.any (checkSlope r307.D)=false := by decide +kernel
def slope307x41 := (r307.triple.rs.drop 41).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x41 : slope307x41.any (checkSlope r307.D)=false := by decide +kernel
def slope307x42 := (r307.triple.rs.drop 42).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x42 : slope307x42.any (checkSlope r307.D)=false := by decide +kernel
def slope307x43 := (r307.triple.rs.drop 43).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x43 : slope307x43.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
