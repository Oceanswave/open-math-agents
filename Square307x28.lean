import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x28 := (r307.triple.rs.drop 28).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x28 : slope307x28.any (checkSlope r307.D)=false := by decide +kernel
def slope307x29 := (r307.triple.rs.drop 29).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x29 : slope307x29.any (checkSlope r307.D)=false := by decide +kernel
def slope307x30 := (r307.triple.rs.drop 30).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x30 : slope307x30.any (checkSlope r307.D)=false := by decide +kernel
def slope307x31 := (r307.triple.rs.drop 31).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x31 : slope307x31.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
