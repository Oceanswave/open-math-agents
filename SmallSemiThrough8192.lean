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
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxHeartbeats 3000000 in
theorem through8192 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1)  (upper : d<8192) : Excludes (a*d) (a*d) := by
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
  exact high7680 ap am dp dm lt large shape (by omega) upper
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
