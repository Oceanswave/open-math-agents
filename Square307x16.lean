import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x16 := (r307.triple.rs.drop 16).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x16 : slope307x16.any (checkSlope r307.D)=false := by decide +kernel
def slope307x17 := (r307.triple.rs.drop 17).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x17 : slope307x17.any (checkSlope r307.D)=false := by decide +kernel
def slope307x18 := (r307.triple.rs.drop 18).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x18 : slope307x18.any (checkSlope r307.D)=false := by decide +kernel
def slope307x19 := (r307.triple.rs.drop 19).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x19 : slope307x19.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
