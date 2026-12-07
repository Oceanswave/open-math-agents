import DirectRow312
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part312x24 := (r312.triple.rs.drop 24).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x24 : part312x24.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x25 := (r312.triple.rs.drop 25).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x25 : part312x25.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x26 := (r312.triple.rs.drop 26).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x26 : part312x26.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x27 := (r312.triple.rs.drop 27).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x27 : part312x27.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube
