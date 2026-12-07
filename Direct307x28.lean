import DirectRow307
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part307x28 := (r307.triple.rs.drop 28).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x28 : part307x28.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x29 := (r307.triple.rs.drop 29).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x29 : part307x29.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x30 := (r307.triple.rs.drop 30).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x30 : part307x30.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x31 := (r307.triple.rs.drop 31).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x31 : part307x31.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube
