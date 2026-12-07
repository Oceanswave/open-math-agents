import DirectRow307
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part307x52 := (r307.triple.rs.drop 52).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x52 : part307x52.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x53 := (r307.triple.rs.drop 53).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x53 : part307x53.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x54 := (r307.triple.rs.drop 54).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x54 : part307x54.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x55 := (r307.triple.rs.drop 55).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x55 : part307x55.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube
