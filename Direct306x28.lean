import DirectRow306
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part306x28 := (r306.triple.rs.drop 28).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x28 : part306x28.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x29 := (r306.triple.rs.drop 29).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x29 : part306x29.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x30 := (r306.triple.rs.drop 30).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x30 : part306x30.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x31 := (r306.triple.rs.drop 31).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x31 : part306x31.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
end PowerfulEuclid.Cube
