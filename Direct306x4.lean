import DirectRow306
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part306x4 := (r306.triple.rs.drop 4).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x4 : part306x4.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x5 := (r306.triple.rs.drop 5).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x5 : part306x5.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x6 := (r306.triple.rs.drop 6).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x6 : part306x6.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x7 := (r306.triple.rs.drop 7).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x7 : part306x7.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
end PowerfulEuclid.Cube
