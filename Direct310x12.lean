import DirectRow310
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part310x12 := (r310.triple.rs.drop 12).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x12 : part310x12.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x13 := (r310.triple.rs.drop 13).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x13 : part310x13.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x14 := (r310.triple.rs.drop 14).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x14 : part310x14.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x15 := (r310.triple.rs.drop 15).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x15 : part310x15.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
end PowerfulEuclid.Cube
