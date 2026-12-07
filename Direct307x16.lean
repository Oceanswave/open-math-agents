import DirectRow307
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def part307x16 := (r307.triple.rs.drop 16).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x16 : part307x16.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x17 := (r307.triple.rs.drop 17).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x17 : part307x17.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x18 := (r307.triple.rs.drop 18).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x18 : part307x18.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
def part307x19 := (r307.triple.rs.drop 19).take 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
theorem ok307x19 : part307x19.any (Sieve.Direct.checkSlope Sieve.modulus r307.D)=false := by decide +kernel
end PowerfulEuclid.Cube
