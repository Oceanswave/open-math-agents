import MidSheetGroup2816x2048
import MidSheetGroup2816x10240
import MidSheetGroup2816x18432
import MidSheetGroup2816x26624
namespace PowerfulEuclid.PrimeFactorBound.GeneralSheets
open PowerfulEuclid.Three PowerfulEuclid.PrimeFactorBound.SmallSemiprime
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem midBlock2816 {c d:ℕ} (cp:c.Prime) (cm:c%8=1) (dp:d.Prime) (dm:d%8=1) (lt:c<d) (big:1520417≤c*d) (cap:17*(c*d)≤1554494099) (cl:2816≤c) (cr:c<3072):Excludes 1554494099 (c*d):=by
  have du : d<32768:=by
    by_contra! more
    have bad:=Nat.mul_le_mul cl more
    omega
  by_cases h2048:d<4096
  · exact mid2816x2048 cp cm dp dm lt big cap cl cr (by omega) h2048
  by_cases h4096:d<6144
  · exact mid2816x4096 cp cm dp dm lt big cap cl cr (by omega) h4096
  by_cases h6144:d<8192
  · exact mid2816x6144 cp cm dp dm lt big cap cl cr (by omega) h6144
  by_cases h8192:d<10240
  · exact mid2816x8192 cp cm dp dm lt big cap cl cr (by omega) h8192
  by_cases h10240:d<12288
  · exact mid2816x10240 cp cm dp dm lt big cap cl cr (by omega) h10240
  by_cases h12288:d<14336
  · exact mid2816x12288 cp cm dp dm lt big cap cl cr (by omega) h12288
  by_cases h14336:d<16384
  · exact mid2816x14336 cp cm dp dm lt big cap cl cr (by omega) h14336
  by_cases h16384:d<18432
  · exact mid2816x16384 cp cm dp dm lt big cap cl cr (by omega) h16384
  by_cases h18432:d<20480
  · exact mid2816x18432 cp cm dp dm lt big cap cl cr (by omega) h18432
  by_cases h20480:d<22528
  · exact mid2816x20480 cp cm dp dm lt big cap cl cr (by omega) h20480
  by_cases h22528:d<24576
  · exact mid2816x22528 cp cm dp dm lt big cap cl cr (by omega) h22528
  by_cases h24576:d<26624
  · exact mid2816x24576 cp cm dp dm lt big cap cl cr (by omega) h24576
  by_cases h26624:d<28672
  · exact mid2816x26624 cp cm dp dm lt big cap cl cr (by omega) h26624
  by_cases h28672:d<30720
  · exact mid2816x28672 cp cm dp dm lt big cap cl cr (by omega) h28672
  exact mid2816x30720 cp cm dp dm lt big cap cl cr (by omega) du
end PowerfulEuclid.PrimeFactorBound.GeneralSheets
