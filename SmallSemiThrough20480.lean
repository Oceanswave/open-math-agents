import SmallSemiHigh0
import SmallSemiHigh512
import SmallSemiHigh1024
import SmallSemiHigh1536
import SmallSemiHigh2048
import SmallSemiHigh2560
import SmallSemiHigh3072
import SmallSemiHigh3584
import SmallSemiHigh4096
import SmallSemiHigh4608
import SmallSemiHigh5120
import SmallSemiHigh5632
import SmallSemiHigh6144
import SmallSemiHigh6656
import SmallSemiHigh7168
import SmallSemiHigh7680
import SmallSemiHigh8192
import SmallSemiHigh8704
import SmallSemiHigh9216
import SmallSemiHigh9728
import SmallSemiHigh10240
import SmallSemiHigh10752
import SmallSemiHigh11264
import SmallSemiHigh11776
import SmallSemiHigh12288
import SmallSemiHigh12800
import SmallSemiHigh13312
import SmallSemiHigh13824
import SmallSemiHigh14336
import SmallSemiHigh14848
import SmallSemiHigh15360
import SmallSemiHigh15872
import SmallSemiHigh16384
import SmallSemiHigh16896
import SmallSemiHigh17408
import SmallSemiHigh17920
import SmallSemiHigh18432
import SmallSemiHigh18944
import SmallSemiHigh19456
import SmallSemiHigh19968
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxHeartbeats 3000000 in
theorem through20480 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1)  (upper : d<20480) : Excludes (a*d) (a*d) := by
  by_cases d0 : d<512
  · exact high0 ap am dp dm lt large shape (by omega) d0
  by_cases d512 : d<1024
  · exact high512 ap am dp dm lt large shape (by omega) d512
  by_cases d1024 : d<1536
  · exact high1024 ap am dp dm lt large shape (by omega) d1024
  by_cases d1536 : d<2048
  · exact high1536 ap am dp dm lt large shape (by omega) d1536
  by_cases d2048 : d<2560
  · exact high2048 ap am dp dm lt large shape (by omega) d2048
  by_cases d2560 : d<3072
  · exact high2560 ap am dp dm lt large shape (by omega) d2560
  by_cases d3072 : d<3584
  · exact high3072 ap am dp dm lt large shape (by omega) d3072
  by_cases d3584 : d<4096
  · exact high3584 ap am dp dm lt large shape (by omega) d3584
  by_cases d4096 : d<4608
  · exact high4096 ap am dp dm lt large shape (by omega) d4096
  by_cases d4608 : d<5120
  · exact high4608 ap am dp dm lt large shape (by omega) d4608
  by_cases d5120 : d<5632
  · exact high5120 ap am dp dm lt large shape (by omega) d5120
  by_cases d5632 : d<6144
  · exact high5632 ap am dp dm lt large shape (by omega) d5632
  by_cases d6144 : d<6656
  · exact high6144 ap am dp dm lt large shape (by omega) d6144
  by_cases d6656 : d<7168
  · exact high6656 ap am dp dm lt large shape (by omega) d6656
  by_cases d7168 : d<7680
  · exact high7168 ap am dp dm lt large shape (by omega) d7168
  by_cases d7680 : d<8192
  · exact high7680 ap am dp dm lt large shape (by omega) d7680
  by_cases d8192 : d<8704
  · exact high8192 ap am dp dm lt large shape (by omega) d8192
  by_cases d8704 : d<9216
  · exact high8704 ap am dp dm lt large shape (by omega) d8704
  by_cases d9216 : d<9728
  · exact high9216 ap am dp dm lt large shape (by omega) d9216
  by_cases d9728 : d<10240
  · exact high9728 ap am dp dm lt large shape (by omega) d9728
  by_cases d10240 : d<10752
  · exact high10240 ap am dp dm lt large shape (by omega) d10240
  by_cases d10752 : d<11264
  · exact high10752 ap am dp dm lt large shape (by omega) d10752
  by_cases d11264 : d<11776
  · exact high11264 ap am dp dm lt large shape (by omega) d11264
  by_cases d11776 : d<12288
  · exact high11776 ap am dp dm lt large shape (by omega) d11776
  by_cases d12288 : d<12800
  · exact high12288 ap am dp dm lt large shape (by omega) d12288
  by_cases d12800 : d<13312
  · exact high12800 ap am dp dm lt large shape (by omega) d12800
  by_cases d13312 : d<13824
  · exact high13312 ap am dp dm lt large shape (by omega) d13312
  by_cases d13824 : d<14336
  · exact high13824 ap am dp dm lt large shape (by omega) d13824
  by_cases d14336 : d<14848
  · exact high14336 ap am dp dm lt large shape (by omega) d14336
  by_cases d14848 : d<15360
  · exact high14848 ap am dp dm lt large shape (by omega) d14848
  by_cases d15360 : d<15872
  · exact high15360 ap am dp dm lt large shape (by omega) d15360
  by_cases d15872 : d<16384
  · exact high15872 ap am dp dm lt large shape (by omega) d15872
  by_cases d16384 : d<16896
  · exact high16384 ap am dp dm lt large shape (by omega) d16384
  by_cases d16896 : d<17408
  · exact high16896 ap am dp dm lt large shape (by omega) d16896
  by_cases d17408 : d<17920
  · exact high17408 ap am dp dm lt large shape (by omega) d17408
  by_cases d17920 : d<18432
  · exact high17920 ap am dp dm lt large shape (by omega) d17920
  by_cases d18432 : d<18944
  · exact high18432 ap am dp dm lt large shape (by omega) d18432
  by_cases d18944 : d<19456
  · exact high18944 ap am dp dm lt large shape (by omega) d18944
  by_cases d19456 : d<19968
  · exact high19456 ap am dp dm lt large shape (by omega) d19456
  exact high19968 ap am dp dm lt large shape (by omega) upper
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
