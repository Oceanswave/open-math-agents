import TightSetup601
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate601x181 : List ℕ := [3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass601x181 : band asFor601 middle601 181 candidate601x181=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule601x181 {a d : ℕ} (ac : a<601) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1449≤d) (hi : d<1617) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup601 ac ap am
  apply at_band pass601x181 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<181+21
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
