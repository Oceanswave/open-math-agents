import PrimitiveSquare
import DirectRow307
namespace PowerfulEuclid.Cube.Primitive
def slope307x32 := (r307.triple.rs.drop 32).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x32 : slope307x32.any (checkSlope r307.D)=false := by decide +kernel
def slope307x33 := (r307.triple.rs.drop 33).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x33 : slope307x33.any (checkSlope r307.D)=false := by decide +kernel
def slope307x34 := (r307.triple.rs.drop 34).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x34 : slope307x34.any (checkSlope r307.D)=false := by decide +kernel
def slope307x35 := (r307.triple.rs.drop 35).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem clear307x35 : slope307x35.any (checkSlope r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube.Primitive
