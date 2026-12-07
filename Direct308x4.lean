import DirectRow308
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part308x4 := (r308.triple.rs.drop 4).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x4 : part308x4.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x5 := (r308.triple.rs.drop 5).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x5 : part308x5.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x6 := (r308.triple.rs.drop 6).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x6 : part308x6.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x7 := (r308.triple.rs.drop 7).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x7 : part308x7.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube
