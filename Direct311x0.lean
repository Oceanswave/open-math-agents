import DirectRow311
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part311x0 := (r311.triple.rs.drop 0).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x0 : part311x0.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x1 := (r311.triple.rs.drop 1).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x1 : part311x1.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x2 := (r311.triple.rs.drop 2).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x2 : part311x2.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x3 := (r311.triple.rs.drop 3).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x3 : part311x3.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube
