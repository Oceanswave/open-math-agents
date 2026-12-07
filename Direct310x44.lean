import DirectRow310
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part310x44 := (r310.triple.rs.drop 44).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x44 : part310x44.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x45 := (r310.triple.rs.drop 45).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x45 : part310x45.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x46 := (r310.triple.rs.drop 46).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x46 : part310x46.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
def part310x47 := (r310.triple.rs.drop 47).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok310x47 : part310x47.any (Sieve.Direct.checkSlope Sieve.modulus r310.D)=false := by decide +kernel
end PowerfulEuclid.Cube
