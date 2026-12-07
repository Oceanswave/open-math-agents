import DirectRow310
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part310x20 := (r310.triple.rs.drop 20).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x20 : part310x20.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x21 := (r310.triple.rs.drop 21).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x21 : part310x21.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x22 := (r310.triple.rs.drop 22).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x22 : part310x22.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x23 := (r310.triple.rs.drop 23).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x23 : part310x23.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
end PowerfulEuclid.Cube
