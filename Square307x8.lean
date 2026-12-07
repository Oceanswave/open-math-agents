import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x8 := (r307.triple.rs.drop 8).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x8 : slope307x8.any (checkSlope r307.D)=false := by decide +kernel
def slope307x9 := (r307.triple.rs.drop 9).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x9 : slope307x9.any (checkSlope r307.D)=false := by decide +kernel
def slope307x10 := (r307.triple.rs.drop 10).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x10 : slope307x10.any (checkSlope r307.D)=false := by decide +kernel
def slope307x11 := (r307.triple.rs.drop 11).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x11 : slope307x11.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
