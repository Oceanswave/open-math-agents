import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x12 := (r307.triple.rs.drop 12).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x12 : slope307x12.any (checkSlope r307.D)=false := by decide +kernel
def slope307x13 := (r307.triple.rs.drop 13).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x13 : slope307x13.any (checkSlope r307.D)=false := by decide +kernel
def slope307x14 := (r307.triple.rs.drop 14).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x14 : slope307x14.any (checkSlope r307.D)=false := by decide +kernel
def slope307x15 := (r307.triple.rs.drop 15).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x15 : slope307x15.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
