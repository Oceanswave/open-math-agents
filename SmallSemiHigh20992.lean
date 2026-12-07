import SemiTile0x20992
import SemiTile512x20992
import SemiTile1024x20992
import SemiTile1536x20992
import SemiTile2048x20992
import SemiTile2560x20992
import SemiTile3072x20992
import SemiTile3584x20992
import SemiTile4096x20992
import SemiTile4608x20992
import SemiTile5120x20992
import SemiTile5632x20992
import SemiTile6144x20992
import SemiTile6656x20992
import SemiTile7168x20992
import SemiTile7680x20992
import SemiTile8192x20992
import SemiTile8704x20992
import SemiTile9216x20992
import SemiTile9728x20992
import SemiTile10240x20992
import SemiTile10752x20992
import SemiTile11264x20992
import SemiTile11776x20992
import SemiTile12288x20992
import SemiTile12800x20992
import SemiTile13312x20992
import SemiTile13824x20992
import SemiTile14336x20992
import SemiTile14848x20992
import SemiTile15360x20992
import SemiTile15872x20992
import SemiTile16384x20992
import SemiTile16896x20992
import SemiTile17408x20992
import SemiTile17920x20992
import SemiTile18432x20992
import SemiTile18944x20992
import SemiTile19456x20992
import SemiTile19968x20992
import SemiTile20480x20992
import SemiTile20992x20992
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxHeartbeats 1500000 in
theorem high20992 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1)  (dlo : 20992≤d) (dhi : d<21504) : Excludes (a*d) (a*d) := by
  by_cases a0 : a<512
  · exact tile0x20992 ap am dp dm lt large shape (by omega) a0 dlo dhi
  by_cases a512 : a<1024
  · exact tile512x20992 ap am dp dm lt large shape (by omega) a512 dlo dhi
  by_cases a1024 : a<1536
  · exact tile1024x20992 ap am dp dm lt large shape (by omega) a1024 dlo dhi
  by_cases a1536 : a<2048
  · exact tile1536x20992 ap am dp dm lt large shape (by omega) a1536 dlo dhi
  by_cases a2048 : a<2560
  · exact tile2048x20992 ap am dp dm lt large shape (by omega) a2048 dlo dhi
  by_cases a2560 : a<3072
  · exact tile2560x20992 ap am dp dm lt large shape (by omega) a2560 dlo dhi
  by_cases a3072 : a<3584
  · exact tile3072x20992 ap am dp dm lt large shape (by omega) a3072 dlo dhi
  by_cases a3584 : a<4096
  · exact tile3584x20992 ap am dp dm lt large shape (by omega) a3584 dlo dhi
  by_cases a4096 : a<4608
  · exact tile4096x20992 ap am dp dm lt large shape (by omega) a4096 dlo dhi
  by_cases a4608 : a<5120
  · exact tile4608x20992 ap am dp dm lt large shape (by omega) a4608 dlo dhi
  by_cases a5120 : a<5632
  · exact tile5120x20992 ap am dp dm lt large shape (by omega) a5120 dlo dhi
  by_cases a5632 : a<6144
  · exact tile5632x20992 ap am dp dm lt large shape (by omega) a5632 dlo dhi
  by_cases a6144 : a<6656
  · exact tile6144x20992 ap am dp dm lt large shape (by omega) a6144 dlo dhi
  by_cases a6656 : a<7168
  · exact tile6656x20992 ap am dp dm lt large shape (by omega) a6656 dlo dhi
  by_cases a7168 : a<7680
  · exact tile7168x20992 ap am dp dm lt large shape (by omega) a7168 dlo dhi
  by_cases a7680 : a<8192
  · exact tile7680x20992 ap am dp dm lt large shape (by omega) a7680 dlo dhi
  by_cases a8192 : a<8704
  · exact tile8192x20992 ap am dp dm lt large shape (by omega) a8192 dlo dhi
  by_cases a8704 : a<9216
  · exact tile8704x20992 ap am dp dm lt large shape (by omega) a8704 dlo dhi
  by_cases a9216 : a<9728
  · exact tile9216x20992 ap am dp dm lt large shape (by omega) a9216 dlo dhi
  by_cases a9728 : a<10240
  · exact tile9728x20992 ap am dp dm lt large shape (by omega) a9728 dlo dhi
  by_cases a10240 : a<10752
  · exact tile10240x20992 ap am dp dm lt large shape (by omega) a10240 dlo dhi
  by_cases a10752 : a<11264
  · exact tile10752x20992 ap am dp dm lt large shape (by omega) a10752 dlo dhi
  by_cases a11264 : a<11776
  · exact tile11264x20992 ap am dp dm lt large shape (by omega) a11264 dlo dhi
  by_cases a11776 : a<12288
  · exact tile11776x20992 ap am dp dm lt large shape (by omega) a11776 dlo dhi
  by_cases a12288 : a<12800
  · exact tile12288x20992 ap am dp dm lt large shape (by omega) a12288 dlo dhi
  by_cases a12800 : a<13312
  · exact tile12800x20992 ap am dp dm lt large shape (by omega) a12800 dlo dhi
  by_cases a13312 : a<13824
  · exact tile13312x20992 ap am dp dm lt large shape (by omega) a13312 dlo dhi
  by_cases a13824 : a<14336
  · exact tile13824x20992 ap am dp dm lt large shape (by omega) a13824 dlo dhi
  by_cases a14336 : a<14848
  · exact tile14336x20992 ap am dp dm lt large shape (by omega) a14336 dlo dhi
  by_cases a14848 : a<15360
  · exact tile14848x20992 ap am dp dm lt large shape (by omega) a14848 dlo dhi
  by_cases a15360 : a<15872
  · exact tile15360x20992 ap am dp dm lt large shape (by omega) a15360 dlo dhi
  by_cases a15872 : a<16384
  · exact tile15872x20992 ap am dp dm lt large shape (by omega) a15872 dlo dhi
  by_cases a16384 : a<16896
  · exact tile16384x20992 ap am dp dm lt large shape (by omega) a16384 dlo dhi
  by_cases a16896 : a<17408
  · exact tile16896x20992 ap am dp dm lt large shape (by omega) a16896 dlo dhi
  by_cases a17408 : a<17920
  · exact tile17408x20992 ap am dp dm lt large shape (by omega) a17408 dlo dhi
  by_cases a17920 : a<18432
  · exact tile17920x20992 ap am dp dm lt large shape (by omega) a17920 dlo dhi
  by_cases a18432 : a<18944
  · exact tile18432x20992 ap am dp dm lt large shape (by omega) a18432 dlo dhi
  by_cases a18944 : a<19456
  · exact tile18944x20992 ap am dp dm lt large shape (by omega) a18944 dlo dhi
  by_cases a19456 : a<19968
  · exact tile19456x20992 ap am dp dm lt large shape (by omega) a19456 dlo dhi
  by_cases a19968 : a<20480
  · exact tile19968x20992 ap am dp dm lt large shape (by omega) a19968 dlo dhi
  by_cases a20480 : a<20992
  · exact tile20480x20992 ap am dp dm lt large shape (by omega) a20480 dlo dhi
  exact tile20992x20992 ap am dp dm lt large shape (by omega) (by omega) dlo dhi
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
