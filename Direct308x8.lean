import DirectRow308
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part308x8 := (r308.triple.rs.drop 8).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x8 : part308x8.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x9 := (r308.triple.rs.drop 9).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x9 : part308x9.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x10 := (r308.triple.rs.drop 10).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x10 : part308x10.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x11 := (r308.triple.rs.drop 11).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x11 : part308x11.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube
