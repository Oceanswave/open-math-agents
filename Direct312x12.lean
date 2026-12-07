import DirectRow312
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part312x12 := (r312.triple.rs.drop 12).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x12 : part312x12.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x13 := (r312.triple.rs.drop 13).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x13 : part312x13.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x14 := (r312.triple.rs.drop 14).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x14 : part312x14.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
def part312x15 := (r312.triple.rs.drop 15).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok312x15 : part312x15.any (Sieve.Direct.checkSlope Sieve.modulus r312.D)=false := by decide +kernel
end PowerfulEuclid.Cube
