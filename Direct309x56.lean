import DirectRow309
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part309x56 := (r309.triple.rs.drop 56).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x56 : part309x56.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x57 := (r309.triple.rs.drop 57).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x57 : part309x57.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x58 := (r309.triple.rs.drop 58).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x58 : part309x58.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x59 := (r309.triple.rs.drop 59).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x59 : part309x59.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
end PowerfulEuclid.Cube
