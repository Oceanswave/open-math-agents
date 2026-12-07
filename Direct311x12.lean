import DirectRow311
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part311x12 := (r311.triple.rs.drop 12).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x12 : part311x12.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x13 := (r311.triple.rs.drop 13).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x13 : part311x13.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x14 := (r311.triple.rs.drop 14).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x14 : part311x14.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x15 := (r311.triple.rs.drop 15).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x15 : part311x15.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube
