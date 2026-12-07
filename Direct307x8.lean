import DirectRow307
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part307x8 := (r307.triple.rs.drop 8).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x8 : part307x8.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x9 := (r307.triple.rs.drop 9).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x9 : part307x9.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x10 := (r307.triple.rs.drop 10).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x10 : part307x10.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x11 := (r307.triple.rs.drop 11).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x11 : part307x11.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube
