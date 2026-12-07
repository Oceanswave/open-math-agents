import DirectRow311
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part311x36 := (r311.triple.rs.drop 36).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x36 : part311x36.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x37 := (r311.triple.rs.drop 37).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x37 : part311x37.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x38 := (r311.triple.rs.drop 38).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x38 : part311x38.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x39 := (r311.triple.rs.drop 39).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x39 : part311x39.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube
