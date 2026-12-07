import DirectRow310
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part310x28 := (r310.triple.rs.drop 28).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x28 : part310x28.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x29 := (r310.triple.rs.drop 29).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x29 : part310x29.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x30 := (r310.triple.rs.drop 30).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x30 : part310x30.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x31 := (r310.triple.rs.drop 31).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x31 : part310x31.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
end PowerfulEuclid.Cube
