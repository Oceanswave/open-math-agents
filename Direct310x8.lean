import DirectRow310
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part310x8 := (r310.triple.rs.drop 8).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x8 : part310x8.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x9 := (r310.triple.rs.drop 9).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x9 : part310x9.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x10 := (r310.triple.rs.drop 10).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x10 : part310x10.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x11 := (r310.triple.rs.drop 11).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x11 : part310x11.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
end PowerfulEuclid.Cube
