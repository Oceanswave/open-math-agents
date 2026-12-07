import DirectRow312
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part312x4 := (r312.triple.rs.drop 4).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x4 : part312x4.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x5 := (r312.triple.rs.drop 5).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x5 : part312x5.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x6 := (r312.triple.rs.drop 6).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x6 : part312x6.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x7 := (r312.triple.rs.drop 7).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x7 : part312x7.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube
