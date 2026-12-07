import ComplementBand89x2136
import ComplementBand89x3160
import ComplementBand89x4184
import ComplementBand89x5208
import ComplementBand89x6232
import ComplementBand89x7256
import ComplementBand89x8280
import ComplementBand89x9304
import ComplementBand89x10328
import ComplementBand89x11352
import ComplementBand89x12376
import ComplementBand89x13400
import ComplementBand89x14424
import ComplementBand89x15448
import ComplementBand89x16472
import ComplementBand89x17496
import ComplementBand89x18520
import ComplementBand89x19544
import ComplementBand89x20568
import ComplementBand89x21592
import ComplementBand89x22616
import ComplementBand89x23640
import ComplementBand89x24664
import ComplementBand89x25688
import ComplementBand89x26712
import ComplementBand89x27736
import ComplementBand89x28760
import ComplementBand89x29784
import ComplementBand89x30808
import ComplementBand89x31832
import ComplementBand89x32856
import ComplementBand89x33880
import ComplementBand89x34904
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through89to281821 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 17089≤q) (hi : q<281825) : ExcludesPrime (89*q) := by
  by_cases l17089 : q<25281
  · exact exclusion89x2136 prime mod (by omega) l17089
  by_cases l25281 : q<33473
  · exact exclusion89x3160 prime mod (by omega) l25281
  by_cases l33473 : q<41665
  · exact exclusion89x4184 prime mod (by omega) l33473
  by_cases l41665 : q<49857
  · exact exclusion89x5208 prime mod (by omega) l41665
  by_cases l49857 : q<58049
  · exact exclusion89x6232 prime mod (by omega) l49857
  by_cases l58049 : q<66241
  · exact exclusion89x7256 prime mod (by omega) l58049
  by_cases l66241 : q<74433
  · exact exclusion89x8280 prime mod (by omega) l66241
  by_cases l74433 : q<82625
  · exact exclusion89x9304 prime mod (by omega) l74433
  by_cases l82625 : q<90817
  · exact exclusion89x10328 prime mod (by omega) l82625
  by_cases l90817 : q<99009
  · exact exclusion89x11352 prime mod (by omega) l90817
  by_cases l99009 : q<107201
  · exact exclusion89x12376 prime mod (by omega) l99009
  by_cases l107201 : q<115393
  · exact exclusion89x13400 prime mod (by omega) l107201
  by_cases l115393 : q<123585
  · exact exclusion89x14424 prime mod (by omega) l115393
  by_cases l123585 : q<131777
  · exact exclusion89x15448 prime mod (by omega) l123585
  by_cases l131777 : q<139969
  · exact exclusion89x16472 prime mod (by omega) l131777
  by_cases l139969 : q<148161
  · exact exclusion89x17496 prime mod (by omega) l139969
  by_cases l148161 : q<156353
  · exact exclusion89x18520 prime mod (by omega) l148161
  by_cases l156353 : q<164545
  · exact exclusion89x19544 prime mod (by omega) l156353
  by_cases l164545 : q<172737
  · exact exclusion89x20568 prime mod (by omega) l164545
  by_cases l172737 : q<180929
  · exact exclusion89x21592 prime mod (by omega) l172737
  by_cases l180929 : q<189121
  · exact exclusion89x22616 prime mod (by omega) l180929
  by_cases l189121 : q<197313
  · exact exclusion89x23640 prime mod (by omega) l189121
  by_cases l197313 : q<205505
  · exact exclusion89x24664 prime mod (by omega) l197313
  by_cases l205505 : q<213697
  · exact exclusion89x25688 prime mod (by omega) l205505
  by_cases l213697 : q<221889
  · exact exclusion89x26712 prime mod (by omega) l213697
  by_cases l221889 : q<230081
  · exact exclusion89x27736 prime mod (by omega) l221889
  by_cases l230081 : q<238273
  · exact exclusion89x28760 prime mod (by omega) l230081
  by_cases l238273 : q<246465
  · exact exclusion89x29784 prime mod (by omega) l238273
  by_cases l246465 : q<254657
  · exact exclusion89x30808 prime mod (by omega) l246465
  by_cases l254657 : q<262849
  · exact exclusion89x31832 prime mod (by omega) l254657
  by_cases l262849 : q<271041
  · exact exclusion89x32856 prime mod (by omega) l262849
  by_cases l271041 : q<279233
  · exact exclusion89x33880 prime mod (by omega) l271041
  exact exclusion89x34904 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
