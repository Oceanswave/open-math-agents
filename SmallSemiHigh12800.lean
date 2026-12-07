import SemiTile0x12800
import SemiTile512x12800
import SemiTile1024x12800
import SemiTile1536x12800
import SemiTile2048x12800
import SemiTile2560x12800
import SemiTile3072x12800
import SemiTile3584x12800
import SemiTile4096x12800
import SemiTile4608x12800
import SemiTile5120x12800
import SemiTile5632x12800
import SemiTile6144x12800
import SemiTile6656x12800
import SemiTile7168x12800
import SemiTile7680x12800
import SemiTile8192x12800
import SemiTile8704x12800
import SemiTile9216x12800
import SemiTile9728x12800
import SemiTile10240x12800
import SemiTile10752x12800
import SemiTile11264x12800
import SemiTile11776x12800
import SemiTile12288x12800
import SemiTile12800x12800
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxHeartbeats 1500000 in
theorem high12800 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1)  (dlo : 12800≤d) (dhi : d<13312) : Excludes (a*d) (a*d) := by
  by_cases a0 : a<512
  · exact tile0x12800 ap am dp dm lt large shape (by omega) a0 dlo dhi
  by_cases a512 : a<1024
  · exact tile512x12800 ap am dp dm lt large shape (by omega) a512 dlo dhi
  by_cases a1024 : a<1536
  · exact tile1024x12800 ap am dp dm lt large shape (by omega) a1024 dlo dhi
  by_cases a1536 : a<2048
  · exact tile1536x12800 ap am dp dm lt large shape (by omega) a1536 dlo dhi
  by_cases a2048 : a<2560
  · exact tile2048x12800 ap am dp dm lt large shape (by omega) a2048 dlo dhi
  by_cases a2560 : a<3072
  · exact tile2560x12800 ap am dp dm lt large shape (by omega) a2560 dlo dhi
  by_cases a3072 : a<3584
  · exact tile3072x12800 ap am dp dm lt large shape (by omega) a3072 dlo dhi
  by_cases a3584 : a<4096
  · exact tile3584x12800 ap am dp dm lt large shape (by omega) a3584 dlo dhi
  by_cases a4096 : a<4608
  · exact tile4096x12800 ap am dp dm lt large shape (by omega) a4096 dlo dhi
  by_cases a4608 : a<5120
  · exact tile4608x12800 ap am dp dm lt large shape (by omega) a4608 dlo dhi
  by_cases a5120 : a<5632
  · exact tile5120x12800 ap am dp dm lt large shape (by omega) a5120 dlo dhi
  by_cases a5632 : a<6144
  · exact tile5632x12800 ap am dp dm lt large shape (by omega) a5632 dlo dhi
  by_cases a6144 : a<6656
  · exact tile6144x12800 ap am dp dm lt large shape (by omega) a6144 dlo dhi
  by_cases a6656 : a<7168
  · exact tile6656x12800 ap am dp dm lt large shape (by omega) a6656 dlo dhi
  by_cases a7168 : a<7680
  · exact tile7168x12800 ap am dp dm lt large shape (by omega) a7168 dlo dhi
  by_cases a7680 : a<8192
  · exact tile7680x12800 ap am dp dm lt large shape (by omega) a7680 dlo dhi
  by_cases a8192 : a<8704
  · exact tile8192x12800 ap am dp dm lt large shape (by omega) a8192 dlo dhi
  by_cases a8704 : a<9216
  · exact tile8704x12800 ap am dp dm lt large shape (by omega) a8704 dlo dhi
  by_cases a9216 : a<9728
  · exact tile9216x12800 ap am dp dm lt large shape (by omega) a9216 dlo dhi
  by_cases a9728 : a<10240
  · exact tile9728x12800 ap am dp dm lt large shape (by omega) a9728 dlo dhi
  by_cases a10240 : a<10752
  · exact tile10240x12800 ap am dp dm lt large shape (by omega) a10240 dlo dhi
  by_cases a10752 : a<11264
  · exact tile10752x12800 ap am dp dm lt large shape (by omega) a10752 dlo dhi
  by_cases a11264 : a<11776
  · exact tile11264x12800 ap am dp dm lt large shape (by omega) a11264 dlo dhi
  by_cases a11776 : a<12288
  · exact tile11776x12800 ap am dp dm lt large shape (by omega) a11776 dlo dhi
  by_cases a12288 : a<12800
  · exact tile12288x12800 ap am dp dm lt large shape (by omega) a12288 dlo dhi
  exact tile12800x12800 ap am dp dm lt large shape (by omega) (by omega) dlo dhi
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
