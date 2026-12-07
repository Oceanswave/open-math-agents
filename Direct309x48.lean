import DirectRow309
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part309x48 := (r309.triple.rs.drop 48).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x48 : part309x48.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x49 := (r309.triple.rs.drop 49).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x49 : part309x49.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x50 := (r309.triple.rs.drop 50).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x50 : part309x50.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x51 := (r309.triple.rs.drop 51).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x51 : part309x51.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
end PowerfulEuclid.Cube
