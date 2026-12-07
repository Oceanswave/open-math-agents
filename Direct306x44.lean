import DirectRow306
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part306x44 := (r306.triple.rs.drop 44).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x44 : part306x44.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x45 := (r306.triple.rs.drop 45).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x45 : part306x45.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x46 := (r306.triple.rs.drop 46).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x46 : part306x46.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x47 := (r306.triple.rs.drop 47).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x47 : part306x47.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
end PowerfulEuclid.Cube
