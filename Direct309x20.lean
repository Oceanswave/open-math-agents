import DirectRow309
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part309x20 := (r309.triple.rs.drop 20).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x20 : part309x20.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x21 := (r309.triple.rs.drop 21).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x21 : part309x21.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x22 := (r309.triple.rs.drop 22).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x22 : part309x22.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x23 := (r309.triple.rs.drop 23).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x23 : part309x23.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
end PowerfulEuclid.Cube
