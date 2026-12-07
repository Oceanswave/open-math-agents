import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x0 := (r307.triple.rs.drop 0).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x0 : slope307x0.any (checkSlope r307.D)=false := by decide +kernel
def slope307x1 := (r307.triple.rs.drop 1).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x1 : slope307x1.any (checkSlope r307.D)=false := by decide +kernel
def slope307x2 := (r307.triple.rs.drop 2).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x2 : slope307x2.any (checkSlope r307.D)=false := by decide +kernel
def slope307x3 := (r307.triple.rs.drop 3).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x3 : slope307x3.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
