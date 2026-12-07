import DirectRow312
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part312x40 := (r312.triple.rs.drop 40).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x40 : part312x40.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x41 := (r312.triple.rs.drop 41).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x41 : part312x41.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x42 := (r312.triple.rs.drop 42).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x42 : part312x42.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x43 := (r312.triple.rs.drop 43).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x43 : part312x43.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube
