import DirectRow306
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part306x32 := (r306.triple.rs.drop 32).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x32 : part306x32.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x33 := (r306.triple.rs.drop 33).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x33 : part306x33.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x34 := (r306.triple.rs.drop 34).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x34 : part306x34.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
def part306x35 := (r306.triple.rs.drop 35).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok306x35 : part306x35.any (Sieve.Direct.checkSlope Sieve.modulus r306.D)=false := by decide +kernel
end PowerfulEuclid.Cube
