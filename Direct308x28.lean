import DirectRow308
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part308x28 := (r308.triple.rs.drop 28).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x28 : part308x28.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x29 := (r308.triple.rs.drop 29).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x29 : part308x29.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x30 := (r308.triple.rs.drop 30).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x30 : part308x30.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x31 := (r308.triple.rs.drop 31).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x31 : part308x31.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube
