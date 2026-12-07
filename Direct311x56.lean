import DirectRow311
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part311x56 := (r311.triple.rs.drop 56).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x56 : part311x56.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x57 := (r311.triple.rs.drop 57).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x57 : part311x57.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x58 := (r311.triple.rs.drop 58).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x58 : part311x58.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x59 := (r311.triple.rs.drop 59).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x59 : part311x59.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube
