import CompleteTwistArithmetic
import TwistThetaTable
import CanonicalTwistWalk
namespace PowerfulEuclid.ThetaIdentity
open TwistThetaTable
open TwistSymbols in
private theorem shared_unique {w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ}
    (law:∀b a l m:ℕ,∀s:Bool,w b a l m s=(if a=0 then 0 else let t:=(b/a*m+l)%64;
      packedEdge (if s then 64-m else m) t+w a (b%a) m t (!s))):w=canonical:=by
  funext b a l m s
  induction a using Nat.strong_induction_on generalizing b l m s with
  | h a ih=>
    rw [law,canonical_law]
    by_cases z:a=0
    · simp only [z,if_true]
    · simp only [if_neg z]
      rw [ih (b%a) (Nat.mod_lt _ (by omega))]
private theorem shareComposite (b:ℕ) (odd:b%2=1):LinkedTwistComposite.twist b=TwistSymbols.twist b:=by
  have e:TwistSymbols.canonical=LinkedTwistComposite.canonical:=(shared_unique LinkedTwistComposite.canonical_law).symm
  rw [←LinkedTwistComposite.canonical_value b odd,←e]
  exact TwistSymbols.canonical_value b odd
private theorem sharePrimeFourA (b:ℕ) (odd:b%2=1):LinkedTwistPrimeFourA.twist b=TwistSymbols.twist b:=by
  have e:TwistSymbols.canonical=LinkedTwistPrimeFourA.canonical:=(shared_unique LinkedTwistPrimeFourA.canonical_law).symm
  rw [←LinkedTwistPrimeFourA.canonical_value b odd,←e]
  exact TwistSymbols.canonical_value b odd
private theorem sharePrimeFourB (b:ℕ) (odd:b%2=1):LinkedTwistPrimeFourB.twist b=TwistSymbols.twist b:=by
  have e:TwistSymbols.canonical=LinkedTwistPrimeFourB.canonical:=(shared_unique LinkedTwistPrimeFourB.canonical_law).symm
  rw [←LinkedTwistPrimeFourB.canonical_value b odd,←e]
  exact TwistSymbols.canonical_value b odd
private theorem sharePrimeOne (b:ℕ) (odd:b%2=1):LinkedTwistPrimeOne.twist b=TwistSymbols.twist b:=by
  have e:TwistSymbols.canonical=LinkedTwistPrimeOne.canonical:=(shared_unique LinkedTwistPrimeOne.canonical_law).symm
  rw [←LinkedTwistPrimeOne.canonical_value b odd,←e]
  exact TwistSymbols.canonical_value b odd
private theorem sharePrimeThree (b:ℕ) (odd:b%2=1):LinkedTwistPrimeThree.twist b=TwistSymbols.twist b:=by
  have e:TwistSymbols.canonical=LinkedTwistPrimeThree.canonical:=(shared_unique LinkedTwistPrimeThree.canonical_law).symm
  rw [←LinkedTwistPrimeThree.canonical_value b odd,←e]
  exact TwistSymbols.canonical_value b odd
private theorem sharePrimeTwo (b:ℕ) (odd:b%2=1):LinkedTwistPrimeTwo.twist b=TwistSymbols.twist b:=by
  have e:TwistSymbols.canonical=LinkedTwistPrimeTwo.canonical:=(shared_unique LinkedTwistPrimeTwo.canonical_law).symm
  rw [←LinkedTwistPrimeTwo.canonical_value b odd,←e]
  exact TwistSymbols.canonical_value b odd
private theorem batch0_correct:∀u∈batch0,TwistSymbols.twist u.1=u.2.1:=by
  intro u hu
  simp only [batch0,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (sharePrimeOne 41 (by decide)).symm.trans LinkedTwistPrimeOne.Value41.value
  · exact (sharePrimeOne 73 (by decide)).symm.trans LinkedTwistPrimeOne.Value73.value
  · exact (sharePrimeOne 89 (by decide)).symm.trans LinkedTwistPrimeOne.Value89.value
  · exact (sharePrimeOne 137 (by decide)).symm.trans LinkedTwistPrimeOne.Value137.value
  · exact (sharePrimeOne 233 (by decide)).symm.trans LinkedTwistPrimeOne.Value233.value
  · exact (sharePrimeOne 241 (by decide)).symm.trans LinkedTwistPrimeOne.Value241.value
  · exact (sharePrimeOne 281 (by decide)).symm.trans LinkedTwistPrimeOne.Value281.value
  · exact (sharePrimeOne 313 (by decide)).symm.trans LinkedTwistPrimeOne.Value313.value
  · exact (sharePrimeOne 353 (by decide)).symm.trans LinkedTwistPrimeOne.Value353.value
  · exact (sharePrimeOne 401 (by decide)).symm.trans LinkedTwistPrimeOne.Value401.value
  · exact (sharePrimeOne 409 (by decide)).symm.trans LinkedTwistPrimeOne.Value409.value
  · exact (sharePrimeOne 449 (by decide)).symm.trans LinkedTwistPrimeOne.Value449.value
  · exact (sharePrimeOne 457 (by decide)).symm.trans LinkedTwistPrimeOne.Value457.value
  · exact (sharePrimeOne 521 (by decide)).symm.trans LinkedTwistPrimeOne.Value521.value
  · exact (sharePrimeOne 569 (by decide)).symm.trans LinkedTwistPrimeOne.Value569.value
  · exact (sharePrimeOne 601 (by decide)).symm.trans LinkedTwistPrimeOne.Value601.value
  · exact (sharePrimeOne 617 (by decide)).symm.trans LinkedTwistPrimeOne.Value617.value
  · exact (shareComposite 697 (by decide)).symm.trans LinkedTwistComposite.Value697.value
  · exact (sharePrimeOne 761 (by decide)).symm.trans LinkedTwistPrimeOne.Value761.value
  · exact (sharePrimeOne 769 (by decide)).symm.trans LinkedTwistPrimeOne.Value769.value
  · exact (sharePrimeOne 809 (by decide)).symm.trans LinkedTwistPrimeOne.Value809.value
  · exact (sharePrimeOne 857 (by decide)).symm.trans LinkedTwistPrimeOne.Value857.value
  · exact (sharePrimeOne 937 (by decide)).symm.trans LinkedTwistPrimeOne.Value937.value
  · exact (sharePrimeOne 953 (by decide)).symm.trans LinkedTwistPrimeOne.Value953.value
  · exact (sharePrimeOne 977 (by decide)).symm.trans LinkedTwistPrimeOne.Value977.value
  · exact (sharePrimeOne 1009 (by decide)).symm.trans LinkedTwistPrimeOne.Value1009.value
  · exact (sharePrimeOne 1033 (by decide)).symm.trans LinkedTwistPrimeOne.Value1033.value
  · exact (sharePrimeOne 1049 (by decide)).symm.trans LinkedTwistPrimeOne.Value1049.value
  · exact (sharePrimeOne 1097 (by decide)).symm.trans LinkedTwistPrimeOne.Value1097.value
  · exact (sharePrimeOne 1129 (by decide)).symm.trans LinkedTwistPrimeOne.Value1129.value
  · exact (sharePrimeOne 1193 (by decide)).symm.trans LinkedTwistPrimeOne.Value1193.value
  · exact (sharePrimeOne 1201 (by decide)).symm.trans LinkedTwistPrimeOne.Value1201.value
private theorem batch1_correct:∀u∈batch1,TwistSymbols.twist u.1=u.2.1:=by
  intro u hu
  simp only [batch1,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (shareComposite 1241 (by decide)).symm.trans LinkedTwistComposite.Value1241.value
  · exact (sharePrimeOne 1249 (by decide)).symm.trans LinkedTwistPrimeOne.Value1249.value
  · exact (sharePrimeOne 1289 (by decide)).symm.trans LinkedTwistPrimeOne.Value1289.value
  · exact (sharePrimeOne 1321 (by decide)).symm.trans LinkedTwistPrimeOne.Value1321.value
  · exact (sharePrimeOne 1361 (by decide)).symm.trans LinkedTwistPrimeOne.Value1361.value
  · exact (sharePrimeOne 1433 (by decide)).symm.trans LinkedTwistPrimeOne.Value1433.value
  · exact (sharePrimeOne 1481 (by decide)).symm.trans LinkedTwistPrimeOne.Value1481.value
  · exact (sharePrimeOne 1489 (by decide)).symm.trans LinkedTwistPrimeOne.Value1489.value
  · exact (sharePrimeOne 1553 (by decide)).symm.trans LinkedTwistPrimeOne.Value1553.value
  · exact (sharePrimeOne 1601 (by decide)).symm.trans LinkedTwistPrimeOne.Value1601.value
  · exact (sharePrimeOne 1609 (by decide)).symm.trans LinkedTwistPrimeOne.Value1609.value
  · exact (shareComposite 1649 (by decide)).symm.trans LinkedTwistComposite.Value1649.value
  · exact (sharePrimeOne 1657 (by decide)).symm.trans LinkedTwistPrimeOne.Value1657.value
  · exact (sharePrimeOne 1697 (by decide)).symm.trans LinkedTwistPrimeOne.Value1697.value
  · exact (sharePrimeOne 1721 (by decide)).symm.trans LinkedTwistPrimeOne.Value1721.value
  · exact (sharePrimeOne 1753 (by decide)).symm.trans LinkedTwistPrimeOne.Value1753.value
  · exact (sharePrimeOne 1801 (by decide)).symm.trans LinkedTwistPrimeOne.Value1801.value
  · exact (sharePrimeOne 1913 (by decide)).symm.trans LinkedTwistPrimeOne.Value1913.value
  · exact (sharePrimeOne 1993 (by decide)).symm.trans LinkedTwistPrimeOne.Value1993.value
  · exact (sharePrimeOne 2017 (by decide)).symm.trans LinkedTwistPrimeOne.Value2017.value
  · exact (sharePrimeOne 2081 (by decide)).symm.trans LinkedTwistPrimeOne.Value2081.value
  · exact (sharePrimeOne 2089 (by decide)).symm.trans LinkedTwistPrimeOne.Value2089.value
  · exact (sharePrimeOne 2113 (by decide)).symm.trans LinkedTwistPrimeOne.Value2113.value
  · exact (sharePrimeOne 2137 (by decide)).symm.trans LinkedTwistPrimeOne.Value2137.value
  · exact (sharePrimeOne 2153 (by decide)).symm.trans LinkedTwistPrimeOne.Value2153.value
  · exact (sharePrimeOne 2161 (by decide)).symm.trans LinkedTwistPrimeOne.Value2161.value
  · exact (sharePrimeOne 2273 (by decide)).symm.trans LinkedTwistPrimeOne.Value2273.value
  · exact (sharePrimeOne 2281 (by decide)).symm.trans LinkedTwistPrimeOne.Value2281.value
  · exact (sharePrimeOne 2297 (by decide)).symm.trans LinkedTwistPrimeOne.Value2297.value
  · exact (sharePrimeOne 2377 (by decide)).symm.trans LinkedTwistPrimeOne.Value2377.value
  · exact (sharePrimeOne 2393 (by decide)).symm.trans LinkedTwistPrimeOne.Value2393.value
  · exact (sharePrimeOne 2441 (by decide)).symm.trans LinkedTwistPrimeOne.Value2441.value
private theorem batch2_correct:∀u∈batch2,TwistSymbols.twist u.1=u.2.1:=by
  intro u hu
  simp only [batch2,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (sharePrimeOne 2473 (by decide)).symm.trans LinkedTwistPrimeOne.Value2473.value
  · exact (sharePrimeOne 2521 (by decide)).symm.trans LinkedTwistPrimeOne.Value2521.value
  · exact (sharePrimeOne 2593 (by decide)).symm.trans LinkedTwistPrimeOne.Value2593.value
  · exact (sharePrimeOne 2609 (by decide)).symm.trans LinkedTwistPrimeOne.Value2609.value
  · exact (sharePrimeOne 2617 (by decide)).symm.trans LinkedTwistPrimeOne.Value2617.value
  · exact (sharePrimeOne 2633 (by decide)).symm.trans LinkedTwistPrimeOne.Value2633.value
  · exact (sharePrimeOne 2689 (by decide)).symm.trans LinkedTwistPrimeOne.Value2689.value
  · exact (sharePrimeOne 2713 (by decide)).symm.trans LinkedTwistPrimeOne.Value2713.value
  · exact (sharePrimeOne 2729 (by decide)).symm.trans LinkedTwistPrimeOne.Value2729.value
  · exact (sharePrimeOne 2777 (by decide)).symm.trans LinkedTwistPrimeOne.Value2777.value
  · exact (sharePrimeOne 2857 (by decide)).symm.trans LinkedTwistPrimeOne.Value2857.value
  · exact (sharePrimeOne 2953 (by decide)).symm.trans LinkedTwistPrimeOne.Value2953.value
  · exact (sharePrimeOne 2969 (by decide)).symm.trans LinkedTwistPrimeOne.Value2969.value
  · exact (sharePrimeOne 3001 (by decide)).symm.trans LinkedTwistPrimeOne.Value3001.value
  · exact (sharePrimeOne 3041 (by decide)).symm.trans LinkedTwistPrimeOne.Value3041.value
  · exact (sharePrimeOne 3049 (by decide)).symm.trans LinkedTwistPrimeOne.Value3049.value
  · exact (sharePrimeOne 3089 (by decide)).symm.trans LinkedTwistPrimeOne.Value3089.value
  · exact (sharePrimeOne 3169 (by decide)).symm.trans LinkedTwistPrimeOne.Value3169.value
  · exact (sharePrimeOne 3209 (by decide)).symm.trans LinkedTwistPrimeOne.Value3209.value
  · exact (sharePrimeOne 3217 (by decide)).symm.trans LinkedTwistPrimeOne.Value3217.value
  · exact (sharePrimeOne 3257 (by decide)).symm.trans LinkedTwistPrimeOne.Value3257.value
  · exact (shareComposite 3281 (by decide)).symm.trans LinkedTwistComposite.Value3281.value
  · exact (sharePrimeOne 3313 (by decide)).symm.trans LinkedTwistPrimeOne.Value3313.value
  · exact (sharePrimeOne 3361 (by decide)).symm.trans LinkedTwistPrimeOne.Value3361.value
  · exact (sharePrimeOne 3433 (by decide)).symm.trans LinkedTwistPrimeOne.Value3433.value
  · exact (sharePrimeOne 3449 (by decide)).symm.trans LinkedTwistPrimeOne.Value3449.value
  · exact (sharePrimeOne 3529 (by decide)).symm.trans LinkedTwistPrimeOne.Value3529.value
  · exact (sharePrimeOne 3593 (by decide)).symm.trans LinkedTwistPrimeOne.Value3593.value
  · exact (sharePrimeOne 3617 (by decide)).symm.trans LinkedTwistPrimeOne.Value3617.value
  · exact (sharePrimeOne 3673 (by decide)).symm.trans LinkedTwistPrimeOne.Value3673.value
  · exact (sharePrimeOne 3761 (by decide)).symm.trans LinkedTwistPrimeOne.Value3761.value
  · exact (sharePrimeOne 3769 (by decide)).symm.trans LinkedTwistPrimeOne.Value3769.value
private theorem batch3_correct:∀u∈batch3,TwistSymbols.twist u.1=u.2.1:=by
  intro u hu
  simp only [batch3,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (sharePrimeOne 3793 (by decide)).symm.trans LinkedTwistPrimeOne.Value3793.value
  · exact (sharePrimeOne 3833 (by decide)).symm.trans LinkedTwistPrimeOne.Value3833.value
  · exact (sharePrimeOne 3881 (by decide)).symm.trans LinkedTwistPrimeOne.Value3881.value
  · exact (sharePrimeOne 3889 (by decide)).symm.trans LinkedTwistPrimeOne.Value3889.value
  · exact (sharePrimeOne 3929 (by decide)).symm.trans LinkedTwistPrimeOne.Value3929.value
  · exact (shareComposite 3961 (by decide)).symm.trans LinkedTwistComposite.Value3961.value
  · exact (shareComposite 3977 (by decide)).symm.trans LinkedTwistComposite.Value3977.value
  · exact (sharePrimeOne 4049 (by decide)).symm.trans LinkedTwistPrimeOne.Value4049.value
  · exact (sharePrimeOne 4057 (by decide)).symm.trans LinkedTwistPrimeOne.Value4057.value
  · exact (sharePrimeOne 4073 (by decide)).symm.trans LinkedTwistPrimeOne.Value4073.value
  · exact (sharePrimeOne 4153 (by decide)).symm.trans LinkedTwistPrimeOne.Value4153.value
  · exact (sharePrimeOne 4201 (by decide)).symm.trans LinkedTwistPrimeOne.Value4201.value
  · exact (sharePrimeOne 4217 (by decide)).symm.trans LinkedTwistPrimeOne.Value4217.value
  · exact (sharePrimeOne 4241 (by decide)).symm.trans LinkedTwistPrimeOne.Value4241.value
  · exact (sharePrimeOne 4273 (by decide)).symm.trans LinkedTwistPrimeOne.Value4273.value
  · exact (sharePrimeOne 4297 (by decide)).symm.trans LinkedTwistPrimeOne.Value4297.value
  · exact (sharePrimeOne 4337 (by decide)).symm.trans LinkedTwistPrimeOne.Value4337.value
  · exact (sharePrimeOne 4409 (by decide)).symm.trans LinkedTwistPrimeOne.Value4409.value
  · exact (sharePrimeOne 4441 (by decide)).symm.trans LinkedTwistPrimeOne.Value4441.value
  · exact (sharePrimeOne 4457 (by decide)).symm.trans LinkedTwistPrimeOne.Value4457.value
  · exact (sharePrimeOne 4513 (by decide)).symm.trans LinkedTwistPrimeOne.Value4513.value
  · exact (sharePrimeOne 4649 (by decide)).symm.trans LinkedTwistPrimeOne.Value4649.value
  · exact (sharePrimeOne 4657 (by decide)).symm.trans LinkedTwistPrimeOne.Value4657.value
  · exact (sharePrimeOne 4673 (by decide)).symm.trans LinkedTwistPrimeOne.Value4673.value
  · exact (sharePrimeOne 4729 (by decide)).symm.trans LinkedTwistPrimeOne.Value4729.value
  · exact (sharePrimeOne 4793 (by decide)).symm.trans LinkedTwistPrimeOne.Value4793.value
  · exact (sharePrimeOne 4801 (by decide)).symm.trans LinkedTwistPrimeOne.Value4801.value
  · exact (sharePrimeOne 4889 (by decide)).symm.trans LinkedTwistPrimeOne.Value4889.value
  · exact (sharePrimeOne 4937 (by decide)).symm.trans LinkedTwistPrimeOne.Value4937.value
  · exact (sharePrimeOne 4969 (by decide)).symm.trans LinkedTwistPrimeOne.Value4969.value
  · exact (sharePrimeTwo 5009 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5009.value
  · exact (sharePrimeTwo 5081 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5081.value
private theorem batch4_correct:∀u∈batch4,TwistSymbols.twist u.1=u.2.1:=by
  intro u hu
  simp only [batch4,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (sharePrimeTwo 5113 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5113.value
  · exact (sharePrimeTwo 5153 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5153.value
  · exact (sharePrimeTwo 5209 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5209.value
  · exact (sharePrimeTwo 5233 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5233.value
  · exact (sharePrimeTwo 5273 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5273.value
  · exact (sharePrimeTwo 5297 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5297.value
  · exact (shareComposite 5321 (by decide)).symm.trans LinkedTwistComposite.Value5321.value
  · exact (sharePrimeTwo 5393 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5393.value
  · exact (sharePrimeTwo 5417 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5417.value
  · exact (sharePrimeTwo 5441 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5441.value
  · exact (sharePrimeTwo 5449 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5449.value
  · exact (sharePrimeTwo 5521 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5521.value
  · exact (sharePrimeTwo 5569 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5569.value
  · exact (sharePrimeTwo 5641 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5641.value
  · exact (sharePrimeTwo 5657 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5657.value
  · exact (sharePrimeTwo 5689 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5689.value
  · exact (sharePrimeTwo 5737 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5737.value
  · exact (sharePrimeTwo 5801 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5801.value
  · exact (sharePrimeTwo 5849 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5849.value
  · exact (sharePrimeTwo 5857 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5857.value
  · exact (sharePrimeTwo 5881 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5881.value
  · exact (sharePrimeTwo 5897 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5897.value
  · exact (sharePrimeTwo 5953 (by decide)).symm.trans LinkedTwistPrimeTwo.Value5953.value
  · exact (shareComposite 6001 (by decide)).symm.trans LinkedTwistComposite.Value6001.value
  · exact (sharePrimeTwo 6073 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6073.value
  · exact (sharePrimeTwo 6089 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6089.value
  · exact (sharePrimeTwo 6113 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6113.value
  · exact (sharePrimeTwo 6121 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6121.value
  · exact (sharePrimeTwo 6217 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6217.value
  · exact (sharePrimeTwo 6257 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6257.value
  · exact (sharePrimeTwo 6329 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6329.value
  · exact (sharePrimeTwo 6337 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6337.value
private theorem batch5_correct:∀u∈batch5,TwistSymbols.twist u.1=u.2.1:=by
  intro u hu
  simp only [batch5,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (sharePrimeTwo 6361 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6361.value
  · exact (sharePrimeTwo 6473 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6473.value
  · exact (sharePrimeTwo 6521 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6521.value
  · exact (sharePrimeTwo 6529 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6529.value
  · exact (sharePrimeTwo 6553 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6553.value
  · exact (sharePrimeTwo 6569 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6569.value
  · exact (sharePrimeTwo 6689 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6689.value
  · exact (sharePrimeTwo 6737 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6737.value
  · exact (sharePrimeTwo 6761 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6761.value
  · exact (sharePrimeTwo 6793 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6793.value
  · exact (sharePrimeTwo 6833 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6833.value
  · exact (sharePrimeTwo 6841 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6841.value
  · exact (sharePrimeTwo 6857 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6857.value
  · exact (shareComposite 6953 (by decide)).symm.trans LinkedTwistComposite.Value6953.value
  · exact (sharePrimeTwo 6961 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6961.value
  · exact (sharePrimeTwo 6977 (by decide)).symm.trans LinkedTwistPrimeTwo.Value6977.value
  · exact (sharePrimeTwo 7001 (by decide)).symm.trans LinkedTwistPrimeTwo.Value7001.value
  · exact (sharePrimeTwo 7121 (by decide)).symm.trans LinkedTwistPrimeTwo.Value7121.value
  · exact (sharePrimeThree 7129 (by decide)).symm.trans LinkedTwistPrimeThree.Value7129.value
  · exact (sharePrimeThree 7177 (by decide)).symm.trans LinkedTwistPrimeThree.Value7177.value
  · exact (sharePrimeThree 7193 (by decide)).symm.trans LinkedTwistPrimeThree.Value7193.value
  · exact (sharePrimeThree 7297 (by decide)).symm.trans LinkedTwistPrimeThree.Value7297.value
  · exact (sharePrimeThree 7321 (by decide)).symm.trans LinkedTwistPrimeThree.Value7321.value
  · exact (sharePrimeThree 7369 (by decide)).symm.trans LinkedTwistPrimeThree.Value7369.value
  · exact (sharePrimeThree 7393 (by decide)).symm.trans LinkedTwistPrimeThree.Value7393.value
  · exact (sharePrimeThree 7417 (by decide)).symm.trans LinkedTwistPrimeThree.Value7417.value
  · exact (sharePrimeThree 7433 (by decide)).symm.trans LinkedTwistPrimeThree.Value7433.value
  · exact (sharePrimeThree 7457 (by decide)).symm.trans LinkedTwistPrimeThree.Value7457.value
  · exact (sharePrimeThree 7481 (by decide)).symm.trans LinkedTwistPrimeThree.Value7481.value
  · exact (sharePrimeThree 7529 (by decide)).symm.trans LinkedTwistPrimeThree.Value7529.value
  · exact (sharePrimeThree 7561 (by decide)).symm.trans LinkedTwistPrimeThree.Value7561.value
  · exact (sharePrimeThree 7577 (by decide)).symm.trans LinkedTwistPrimeThree.Value7577.value
private theorem batch6_correct:∀u∈batch6,TwistSymbols.twist u.1=u.2.1:=by
  intro u hu
  simp only [batch6,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (sharePrimeThree 7649 (by decide)).symm.trans LinkedTwistPrimeThree.Value7649.value
  · exact (sharePrimeThree 7673 (by decide)).symm.trans LinkedTwistPrimeThree.Value7673.value
  · exact (sharePrimeThree 7681 (by decide)).symm.trans LinkedTwistPrimeThree.Value7681.value
  · exact (sharePrimeThree 7753 (by decide)).symm.trans LinkedTwistPrimeThree.Value7753.value
  · exact (sharePrimeThree 7793 (by decide)).symm.trans LinkedTwistPrimeThree.Value7793.value
  · exact (sharePrimeThree 7817 (by decide)).symm.trans LinkedTwistPrimeThree.Value7817.value
  · exact (sharePrimeThree 7841 (by decide)).symm.trans LinkedTwistPrimeThree.Value7841.value
  · exact (sharePrimeThree 7873 (by decide)).symm.trans LinkedTwistPrimeThree.Value7873.value
  · exact (shareComposite 7913 (by decide)).symm.trans LinkedTwistComposite.Value7913.value
  · exact (sharePrimeThree 7937 (by decide)).symm.trans LinkedTwistPrimeThree.Value7937.value
  · exact (sharePrimeThree 7993 (by decide)).symm.trans LinkedTwistPrimeThree.Value7993.value
  · exact (sharePrimeThree 8009 (by decide)).symm.trans LinkedTwistPrimeThree.Value8009.value
  · exact (sharePrimeThree 8089 (by decide)).symm.trans LinkedTwistPrimeThree.Value8089.value
  · exact (sharePrimeThree 8161 (by decide)).symm.trans LinkedTwistPrimeThree.Value8161.value
  · exact (sharePrimeThree 8209 (by decide)).symm.trans LinkedTwistPrimeThree.Value8209.value
  · exact (sharePrimeThree 8233 (by decide)).symm.trans LinkedTwistPrimeThree.Value8233.value
  · exact (shareComposite 8249 (by decide)).symm.trans LinkedTwistComposite.Value8249.value
  · exact (sharePrimeThree 8273 (by decide)).symm.trans LinkedTwistPrimeThree.Value8273.value
  · exact (sharePrimeThree 8297 (by decide)).symm.trans LinkedTwistPrimeThree.Value8297.value
  · exact (sharePrimeThree 8329 (by decide)).symm.trans LinkedTwistPrimeThree.Value8329.value
  · exact (sharePrimeThree 8353 (by decide)).symm.trans LinkedTwistPrimeThree.Value8353.value
  · exact (sharePrimeThree 8369 (by decide)).symm.trans LinkedTwistPrimeThree.Value8369.value
  · exact (sharePrimeThree 8377 (by decide)).symm.trans LinkedTwistPrimeThree.Value8377.value
  · exact (sharePrimeThree 8513 (by decide)).symm.trans LinkedTwistPrimeThree.Value8513.value
  · exact (sharePrimeThree 8521 (by decide)).symm.trans LinkedTwistPrimeThree.Value8521.value
  · exact (sharePrimeFourA 8537 (by decide)).symm.trans LinkedTwistPrimeFourA.Value8537.value
  · exact (sharePrimeFourA 8609 (by decide)).symm.trans LinkedTwistPrimeFourA.Value8609.value
  · exact (sharePrimeFourA 8641 (by decide)).symm.trans LinkedTwistPrimeFourA.Value8641.value
  · exact (sharePrimeFourA 8681 (by decide)).symm.trans LinkedTwistPrimeFourA.Value8681.value
  · exact (sharePrimeFourA 8689 (by decide)).symm.trans LinkedTwistPrimeFourA.Value8689.value
  · exact (sharePrimeFourA 8713 (by decide)).symm.trans LinkedTwistPrimeFourA.Value8713.value
  · exact (sharePrimeFourA 8761 (by decide)).symm.trans LinkedTwistPrimeFourA.Value8761.value
private theorem batch7_correct:∀u∈batch7,TwistSymbols.twist u.1=u.2.1:=by
  intro u hu
  simp only [batch7,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (sharePrimeFourA 8849 (by decide)).symm.trans LinkedTwistPrimeFourA.Value8849.value
  · exact (shareComposite 8857 (by decide)).symm.trans LinkedTwistComposite.Value8857.value
  · exact (sharePrimeFourA 8929 (by decide)).symm.trans LinkedTwistPrimeFourA.Value8929.value
  · exact (sharePrimeFourA 8969 (by decide)).symm.trans LinkedTwistPrimeFourA.Value8969.value
  · exact (sharePrimeFourA 9001 (by decide)).symm.trans LinkedTwistPrimeFourA.Value9001.value
  · exact (sharePrimeFourA 9041 (by decide)).symm.trans LinkedTwistPrimeFourA.Value9041.value
  · exact (sharePrimeFourA 9049 (by decide)).symm.trans LinkedTwistPrimeFourA.Value9049.value
  · exact (sharePrimeFourA 9137 (by decide)).symm.trans LinkedTwistPrimeFourA.Value9137.value
  · exact (sharePrimeFourA 9161 (by decide)).symm.trans LinkedTwistPrimeFourA.Value9161.value
  · exact (sharePrimeFourA 9209 (by decide)).symm.trans LinkedTwistPrimeFourA.Value9209.value
  · exact (sharePrimeFourA 9241 (by decide)).symm.trans LinkedTwistPrimeFourA.Value9241.value
  · exact (sharePrimeFourB 9257 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9257.value
  · exact (sharePrimeFourB 9337 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9337.value
  · exact (sharePrimeFourB 9377 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9377.value
  · exact (sharePrimeFourB 9433 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9433.value
  · exact (sharePrimeFourB 9473 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9473.value
  · exact (sharePrimeFourB 9497 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9497.value
  · exact (sharePrimeFourB 9521 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9521.value
  · exact (sharePrimeFourB 9601 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9601.value
  · exact (shareComposite 9673 (by decide)).symm.trans LinkedTwistComposite.Value9673.value
  · exact (sharePrimeFourB 9689 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9689.value
  · exact (sharePrimeFourB 9697 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9697.value
  · exact (sharePrimeFourB 9721 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9721.value
  · exact (sharePrimeFourB 9769 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9769.value
  · exact (sharePrimeFourB 9817 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9817.value
  · exact (sharePrimeFourB 9833 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9833.value
  · exact (sharePrimeFourB 9929 (by decide)).symm.trans LinkedTwistPrimeFourB.Value9929.value
theorem values_correct:∀u∈values,TwistSymbols.twist u.1=u.2.1:=by
  simp only [values,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨batch0_correct,batch1_correct⟩,batch2_correct⟩,batch3_correct⟩,batch4_correct⟩,batch5_correct⟩,batch6_correct⟩,batch7_correct⟩

theorem finite_square_identity {b:ℕ} (eligible:b∈CongruentFilter.candidates):
    2*TwistSymbols.twist b=(2*(reps b 32 17:ℤ)-(reps b 8 35:ℤ))^2:=by
  rw [←inputs] at eligible
  obtain ⟨⟨k,v,a,d⟩,member,rfl⟩:=List.mem_map.mp eligible
  obtain ⟨A,B,identity⟩:=exact_counts member
  change 2*TwistSymbols.twist k=(2*(reps k 32 17:ℤ)-(reps k 8 35:ℤ))^2
  have value:TwistSymbols.twist k=v:=values_correct _ member
  rwa [value,A,B]
#print axioms values_correct
#print axioms finite_square_identity
end PowerfulEuclid.ThetaIdentity
