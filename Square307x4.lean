import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x4 := (r307.triple.rs.drop 4).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x4 : slope307x4.any (checkSlope r307.D)=false := by decide +kernel
def slope307x5 := (r307.triple.rs.drop 5).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x5 : slope307x5.any (checkSlope r307.D)=false := by decide +kernel
def slope307x6 := (r307.triple.rs.drop 6).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x6 : slope307x6.any (checkSlope r307.D)=false := by decide +kernel
def slope307x7 := (r307.triple.rs.drop 7).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x7 : slope307x7.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
