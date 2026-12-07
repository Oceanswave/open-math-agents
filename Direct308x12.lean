import DirectRow308
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part308x12 := (r308.triple.rs.drop 12).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x12 : part308x12.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x13 := (r308.triple.rs.drop 13).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x13 : part308x13.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x14 := (r308.triple.rs.drop 14).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x14 : part308x14.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
def part308x15 := (r308.triple.rs.drop 15).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok308x15 : part308x15.any (Sieve.Direct.checkSlope Sieve.modulus r308.D)=false := by decide +kernel
end PowerfulEuclid.Cube
