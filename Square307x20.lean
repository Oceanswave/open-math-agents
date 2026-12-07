import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x20 := (r307.triple.rs.drop 20).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x20 : slope307x20.any (checkSlope r307.D)=false := by decide +kernel
def slope307x21 := (r307.triple.rs.drop 21).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x21 : slope307x21.any (checkSlope r307.D)=false := by decide +kernel
def slope307x22 := (r307.triple.rs.drop 22).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x22 : slope307x22.any (checkSlope r307.D)=false := by decide +kernel
def slope307x23 := (r307.triple.rs.drop 23).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x23 : slope307x23.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
