import DirectRow308
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part308x24 := (r308.triple.rs.drop 24).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x24 : part308x24.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x25 := (r308.triple.rs.drop 25).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x25 : part308x25.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x26 := (r308.triple.rs.drop 26).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x26 : part308x26.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x27 := (r308.triple.rs.drop 27).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x27 : part308x27.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube
