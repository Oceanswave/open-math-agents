import DirectRow307
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part307x12 := (r307.triple.rs.drop 12).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x12 : part307x12.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x13 := (r307.triple.rs.drop 13).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x13 : part307x13.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x14 := (r307.triple.rs.drop 14).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x14 : part307x14.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x15 := (r307.triple.rs.drop 15).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x15 : part307x15.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube
