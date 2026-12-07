import DirectRow311
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part311x32 := (r311.triple.rs.drop 32).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x32 : part311x32.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x33 := (r311.triple.rs.drop 33).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x33 : part311x33.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x34 := (r311.triple.rs.drop 34).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x34 : part311x34.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
def part311x35 := (r311.triple.rs.drop 35).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok311x35 : part311x35.any (Sieve.Direct.checkSlope Sieve.modulus r311.D)=false := by decide +kernel
end PowerfulEuclid.Cube
