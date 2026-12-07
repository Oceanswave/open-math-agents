import DirectRow312
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part312x60 := (r312.triple.rs.drop 60).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x60 : part312x60.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x61 := (r312.triple.rs.drop 61).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x61 : part312x61.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x62 := (r312.triple.rs.drop 62).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x62 : part312x62.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x63 := (r312.triple.rs.drop 63).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x63 : part312x63.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube
