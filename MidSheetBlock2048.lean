import MidSheetGroup2048x2048
import MidSheetGroup2048x10240
import MidSheetGroup2048x18432
import MidSheetGroup2048x26624
import MidSheetGroup2048x34816
import MidSheetGroup2048x43008
namespace PowerfulEuclid.PrimeFactorBound.GeneralSheets
open PowerfulEuclid.Three PowerfulEuclid.PrimeFactorBound.SmallSemiprime
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem midBlock2048 {c d:ℕ} (cp:c.Prime) (cm:c%8=1) (dp:d.Prime) (dm:d%8=1) (lt:c<d) (big:1520417≤c*d) (cap:17*(c*d)≤1554494099) (cl:2048≤c) (cr:c<2304):Excludes 1554494099 (c*d):=by
  have du : d<45056:=by
    by_contra! more
    have bad:=Nat.mul_le_mul cl more
    omega
  by_cases h2048:d<4096
  · exact mid2048x2048 cp cm dp dm lt big cap cl cr (by omega) h2048
  by_cases h4096:d<6144
  · exact mid2048x4096 cp cm dp dm lt big cap cl cr (by omega) h4096
  by_cases h6144:d<8192
  · exact mid2048x6144 cp cm dp dm lt big cap cl cr (by omega) h6144
  by_cases h8192:d<10240
  · exact mid2048x8192 cp cm dp dm lt big cap cl cr (by omega) h8192
  by_cases h10240:d<12288
  · exact mid2048x10240 cp cm dp dm lt big cap cl cr (by omega) h10240
  by_cases h12288:d<14336
  · exact mid2048x12288 cp cm dp dm lt big cap cl cr (by omega) h12288
  by_cases h14336:d<16384
  · exact mid2048x14336 cp cm dp dm lt big cap cl cr (by omega) h14336
  by_cases h16384:d<18432
  · exact mid2048x16384 cp cm dp dm lt big cap cl cr (by omega) h16384
  by_cases h18432:d<20480
  · exact mid2048x18432 cp cm dp dm lt big cap cl cr (by omega) h18432
  by_cases h20480:d<22528
  · exact mid2048x20480 cp cm dp dm lt big cap cl cr (by omega) h20480
  by_cases h22528:d<24576
  · exact mid2048x22528 cp cm dp dm lt big cap cl cr (by omega) h22528
  by_cases h24576:d<26624
  · exact mid2048x24576 cp cm dp dm lt big cap cl cr (by omega) h24576
  by_cases h26624:d<28672
  · exact mid2048x26624 cp cm dp dm lt big cap cl cr (by omega) h26624
  by_cases h28672:d<30720
  · exact mid2048x28672 cp cm dp dm lt big cap cl cr (by omega) h28672
  by_cases h30720:d<32768
  · exact mid2048x30720 cp cm dp dm lt big cap cl cr (by omega) h30720
  by_cases h32768:d<34816
  · exact mid2048x32768 cp cm dp dm lt big cap cl cr (by omega) h32768
  by_cases h34816:d<36864
  · exact mid2048x34816 cp cm dp dm lt big cap cl cr (by omega) h34816
  by_cases h36864:d<38912
  · exact mid2048x36864 cp cm dp dm lt big cap cl cr (by omega) h36864
  by_cases h38912:d<40960
  · exact mid2048x38912 cp cm dp dm lt big cap cl cr (by omega) h38912
  by_cases h40960:d<43008
  · exact mid2048x40960 cp cm dp dm lt big cap cl cr (by omega) h40960
  exact mid2048x43008 cp cm dp dm lt big cap cl cr (by omega) du
end PowerfulEuclid.PrimeFactorBound.GeneralSheets
