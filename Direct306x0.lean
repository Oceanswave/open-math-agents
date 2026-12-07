import DirectRow306
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part306x0 := (r306.triple.rs.drop 0).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x0 : part306x0.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x1 := (r306.triple.rs.drop 1).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x1 : part306x1.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x2 := (r306.triple.rs.drop 2).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x2 : part306x2.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x3 := (r306.triple.rs.drop 3).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x3 : part306x3.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
end PowerfulEuclid.Cube
