import DirectRow309
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part309x40 := (r309.triple.rs.drop 40).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x40 : part309x40.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x41 := (r309.triple.rs.drop 41).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x41 : part309x41.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x42 := (r309.triple.rs.drop 42).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x42 : part309x42.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x43 := (r309.triple.rs.drop 43).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x43 : part309x43.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
end PowerfulEuclid.Cube
