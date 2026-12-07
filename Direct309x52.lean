import DirectRow309
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part309x52 := (r309.triple.rs.drop 52).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x52 : part309x52.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x53 := (r309.triple.rs.drop 53).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x53 : part309x53.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x54 := (r309.triple.rs.drop 54).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x54 : part309x54.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
def part309x55 := (r309.triple.rs.drop 55).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok309x55 : part309x55.any (Sieve.Direct.checkSlope Sieve.modulus r309.D)=false := by decide +kernel
end PowerfulEuclid.Cube
