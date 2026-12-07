import PrimeDiv456324x1024
import PrimeDiv457348x1024
import PrimeDiv458372x1024
import PrimeDiv459396x1024
import PrimeDiv460420x1024
import PrimeDiv461444x1024
import PrimeDiv462468x1024
import PrimeDiv463492x1024
import PrimeDiv464516x1024
import PrimeDiv465540x1024
import PrimeDiv466564x1024
import PrimeDiv467588x1024
import PrimeDiv468612x1024
import PrimeDiv469636x1024
import PrimeDiv470660x1024
import PrimeDiv471684x1024
import PrimeDiv472708x1024
import PrimeDiv473732x1024
import PrimeDiv474756x1024
import PrimeDiv475780x1024
import PrimeDiv476804x1024
import PrimeDiv477828x1024
import PrimeDiv478852x1024
import PrimeDiv479876x1024
import PrimeDiv480900x1024
import PrimeDiv481924x1024
import PrimeDiv482948x1024
import PrimeDiv483972x1024
import PrimeDiv484996x1024
import PrimeDiv486020x1024
import PrimeDiv487044x1024
import PrimeDiv488068x1024
import PrimeDiv489092x1024
import PrimeDiv490116x1024
import PrimeDiv491140x1024
import PrimeDiv492164x1024
import PrimeDiv493188x1024
import PrimeDiv494212x1024
import PrimeDiv495236x1024
import PrimeDiv496260x1024
import PrimeDiv497284x1024
import PrimeDiv498308x1024
import PrimeDiv499332x1024
import PrimeDiv500356x1024
import PrimeDiv501380x1024
import PrimeDiv502404x1024
import PrimeDiv503428x1024
import PrimeDiv504452x1024
import PrimeDiv505476x1024
import PrimeDiv506500x1024
import PrimeDiv507524x1024
import PrimeDiv508548x1024
import PrimeDiv509572x1024
import PrimeDiv510596x1024
import PrimeDiv511620x1024
import PrimeDiv512644x1024
import PrimeDiv513668x1024
import PrimeDiv514692x1024
import PrimeDiv515716x1024
import PrimeDiv516740x1024
import PrimeDiv517764x1024
import PrimeDiv518788x1024
import PrimeDiv519812x1024
import PrimeDiv520836x1024

namespace PowerfulEuclid.PrimeFactorBound
theorem range3650593to3666977 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3650593≤p) (hi : p<3666977) : Excludes 5687575723 p := by
  by_cases h : p<3658785
  · exact excludes456324 prime mod lo h
  · exact excludes457348 prime mod (by omega) hi
theorem range3666977to3683361 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3666977≤p) (hi : p<3683361) : Excludes 5687575723 p := by
  by_cases h : p<3675169
  · exact excludes458372 prime mod lo h
  · exact excludes459396 prime mod (by omega) hi
theorem range3650593to3683361 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3650593≤p) (hi : p<3683361) : Excludes 5687575723 p := by
  by_cases h : p<3666977
  · exact range3650593to3666977 prime mod lo h
  · exact range3666977to3683361 prime mod (by omega) hi
theorem range3683361to3699745 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3683361≤p) (hi : p<3699745) : Excludes 5687575723 p := by
  by_cases h : p<3691553
  · exact excludes460420 prime mod lo h
  · exact excludes461444 prime mod (by omega) hi
theorem range3699745to3716129 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3699745≤p) (hi : p<3716129) : Excludes 5687575723 p := by
  by_cases h : p<3707937
  · exact excludes462468 prime mod lo h
  · exact excludes463492 prime mod (by omega) hi
theorem range3683361to3716129 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3683361≤p) (hi : p<3716129) : Excludes 5687575723 p := by
  by_cases h : p<3699745
  · exact range3683361to3699745 prime mod lo h
  · exact range3699745to3716129 prime mod (by omega) hi
theorem range3650593to3716129 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3650593≤p) (hi : p<3716129) : Excludes 5687575723 p := by
  by_cases h : p<3683361
  · exact range3650593to3683361 prime mod lo h
  · exact range3683361to3716129 prime mod (by omega) hi
theorem range3716129to3732513 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3716129≤p) (hi : p<3732513) : Excludes 5687575723 p := by
  by_cases h : p<3724321
  · exact excludes464516 prime mod lo h
  · exact excludes465540 prime mod (by omega) hi
theorem range3732513to3748897 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3732513≤p) (hi : p<3748897) : Excludes 5687575723 p := by
  by_cases h : p<3740705
  · exact excludes466564 prime mod lo h
  · exact excludes467588 prime mod (by omega) hi
theorem range3716129to3748897 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3716129≤p) (hi : p<3748897) : Excludes 5687575723 p := by
  by_cases h : p<3732513
  · exact range3716129to3732513 prime mod lo h
  · exact range3732513to3748897 prime mod (by omega) hi
theorem range3748897to3765281 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3748897≤p) (hi : p<3765281) : Excludes 5687575723 p := by
  by_cases h : p<3757089
  · exact excludes468612 prime mod lo h
  · exact excludes469636 prime mod (by omega) hi
theorem range3765281to3781665 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3765281≤p) (hi : p<3781665) : Excludes 5687575723 p := by
  by_cases h : p<3773473
  · exact excludes470660 prime mod lo h
  · exact excludes471684 prime mod (by omega) hi
theorem range3748897to3781665 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3748897≤p) (hi : p<3781665) : Excludes 5687575723 p := by
  by_cases h : p<3765281
  · exact range3748897to3765281 prime mod lo h
  · exact range3765281to3781665 prime mod (by omega) hi
theorem range3716129to3781665 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3716129≤p) (hi : p<3781665) : Excludes 5687575723 p := by
  by_cases h : p<3748897
  · exact range3716129to3748897 prime mod lo h
  · exact range3748897to3781665 prime mod (by omega) hi
theorem range3650593to3781665 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3650593≤p) (hi : p<3781665) : Excludes 5687575723 p := by
  by_cases h : p<3716129
  · exact range3650593to3716129 prime mod lo h
  · exact range3716129to3781665 prime mod (by omega) hi
theorem range3781665to3798049 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3781665≤p) (hi : p<3798049) : Excludes 5687575723 p := by
  by_cases h : p<3789857
  · exact excludes472708 prime mod lo h
  · exact excludes473732 prime mod (by omega) hi
theorem range3798049to3814433 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3798049≤p) (hi : p<3814433) : Excludes 5687575723 p := by
  by_cases h : p<3806241
  · exact excludes474756 prime mod lo h
  · exact excludes475780 prime mod (by omega) hi
theorem range3781665to3814433 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3781665≤p) (hi : p<3814433) : Excludes 5687575723 p := by
  by_cases h : p<3798049
  · exact range3781665to3798049 prime mod lo h
  · exact range3798049to3814433 prime mod (by omega) hi
theorem range3814433to3830817 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3814433≤p) (hi : p<3830817) : Excludes 5687575723 p := by
  by_cases h : p<3822625
  · exact excludes476804 prime mod lo h
  · exact excludes477828 prime mod (by omega) hi
theorem range3830817to3847201 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3830817≤p) (hi : p<3847201) : Excludes 5687575723 p := by
  by_cases h : p<3839009
  · exact excludes478852 prime mod lo h
  · exact excludes479876 prime mod (by omega) hi
theorem range3814433to3847201 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3814433≤p) (hi : p<3847201) : Excludes 5687575723 p := by
  by_cases h : p<3830817
  · exact range3814433to3830817 prime mod lo h
  · exact range3830817to3847201 prime mod (by omega) hi
theorem range3781665to3847201 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3781665≤p) (hi : p<3847201) : Excludes 5687575723 p := by
  by_cases h : p<3814433
  · exact range3781665to3814433 prime mod lo h
  · exact range3814433to3847201 prime mod (by omega) hi
theorem range3847201to3863585 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3847201≤p) (hi : p<3863585) : Excludes 5687575723 p := by
  by_cases h : p<3855393
  · exact excludes480900 prime mod lo h
  · exact excludes481924 prime mod (by omega) hi
theorem range3863585to3879969 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3863585≤p) (hi : p<3879969) : Excludes 5687575723 p := by
  by_cases h : p<3871777
  · exact excludes482948 prime mod lo h
  · exact excludes483972 prime mod (by omega) hi
theorem range3847201to3879969 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3847201≤p) (hi : p<3879969) : Excludes 5687575723 p := by
  by_cases h : p<3863585
  · exact range3847201to3863585 prime mod lo h
  · exact range3863585to3879969 prime mod (by omega) hi
theorem range3879969to3896353 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3879969≤p) (hi : p<3896353) : Excludes 5687575723 p := by
  by_cases h : p<3888161
  · exact excludes484996 prime mod lo h
  · exact excludes486020 prime mod (by omega) hi
theorem range3896353to3912737 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3896353≤p) (hi : p<3912737) : Excludes 5687575723 p := by
  by_cases h : p<3904545
  · exact excludes487044 prime mod lo h
  · exact excludes488068 prime mod (by omega) hi
theorem range3879969to3912737 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3879969≤p) (hi : p<3912737) : Excludes 5687575723 p := by
  by_cases h : p<3896353
  · exact range3879969to3896353 prime mod lo h
  · exact range3896353to3912737 prime mod (by omega) hi
theorem range3847201to3912737 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3847201≤p) (hi : p<3912737) : Excludes 5687575723 p := by
  by_cases h : p<3879969
  · exact range3847201to3879969 prime mod lo h
  · exact range3879969to3912737 prime mod (by omega) hi
theorem range3781665to3912737 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3781665≤p) (hi : p<3912737) : Excludes 5687575723 p := by
  by_cases h : p<3847201
  · exact range3781665to3847201 prime mod lo h
  · exact range3847201to3912737 prime mod (by omega) hi
theorem range3650593to3912737 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3650593≤p) (hi : p<3912737) : Excludes 5687575723 p := by
  by_cases h : p<3781665
  · exact range3650593to3781665 prime mod lo h
  · exact range3781665to3912737 prime mod (by omega) hi
theorem range3912737to3929121 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3912737≤p) (hi : p<3929121) : Excludes 5687575723 p := by
  by_cases h : p<3920929
  · exact excludes489092 prime mod lo h
  · exact excludes490116 prime mod (by omega) hi
theorem range3929121to3945505 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3929121≤p) (hi : p<3945505) : Excludes 5687575723 p := by
  by_cases h : p<3937313
  · exact excludes491140 prime mod lo h
  · exact excludes492164 prime mod (by omega) hi
theorem range3912737to3945505 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3912737≤p) (hi : p<3945505) : Excludes 5687575723 p := by
  by_cases h : p<3929121
  · exact range3912737to3929121 prime mod lo h
  · exact range3929121to3945505 prime mod (by omega) hi
theorem range3945505to3961889 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3945505≤p) (hi : p<3961889) : Excludes 5687575723 p := by
  by_cases h : p<3953697
  · exact excludes493188 prime mod lo h
  · exact excludes494212 prime mod (by omega) hi
theorem range3961889to3978273 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3961889≤p) (hi : p<3978273) : Excludes 5687575723 p := by
  by_cases h : p<3970081
  · exact excludes495236 prime mod lo h
  · exact excludes496260 prime mod (by omega) hi
theorem range3945505to3978273 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3945505≤p) (hi : p<3978273) : Excludes 5687575723 p := by
  by_cases h : p<3961889
  · exact range3945505to3961889 prime mod lo h
  · exact range3961889to3978273 prime mod (by omega) hi
theorem range3912737to3978273 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3912737≤p) (hi : p<3978273) : Excludes 5687575723 p := by
  by_cases h : p<3945505
  · exact range3912737to3945505 prime mod lo h
  · exact range3945505to3978273 prime mod (by omega) hi
theorem range3978273to3994657 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3978273≤p) (hi : p<3994657) : Excludes 5687575723 p := by
  by_cases h : p<3986465
  · exact excludes497284 prime mod lo h
  · exact excludes498308 prime mod (by omega) hi
theorem range3994657to4011041 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3994657≤p) (hi : p<4011041) : Excludes 5687575723 p := by
  by_cases h : p<4002849
  · exact excludes499332 prime mod lo h
  · exact excludes500356 prime mod (by omega) hi
theorem range3978273to4011041 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3978273≤p) (hi : p<4011041) : Excludes 5687575723 p := by
  by_cases h : p<3994657
  · exact range3978273to3994657 prime mod lo h
  · exact range3994657to4011041 prime mod (by omega) hi
theorem range4011041to4027425 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4011041≤p) (hi : p<4027425) : Excludes 5687575723 p := by
  by_cases h : p<4019233
  · exact excludes501380 prime mod lo h
  · exact excludes502404 prime mod (by omega) hi
theorem range4027425to4043809 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4027425≤p) (hi : p<4043809) : Excludes 5687575723 p := by
  by_cases h : p<4035617
  · exact excludes503428 prime mod lo h
  · exact excludes504452 prime mod (by omega) hi
theorem range4011041to4043809 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4011041≤p) (hi : p<4043809) : Excludes 5687575723 p := by
  by_cases h : p<4027425
  · exact range4011041to4027425 prime mod lo h
  · exact range4027425to4043809 prime mod (by omega) hi
theorem range3978273to4043809 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3978273≤p) (hi : p<4043809) : Excludes 5687575723 p := by
  by_cases h : p<4011041
  · exact range3978273to4011041 prime mod lo h
  · exact range4011041to4043809 prime mod (by omega) hi
theorem range3912737to4043809 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3912737≤p) (hi : p<4043809) : Excludes 5687575723 p := by
  by_cases h : p<3978273
  · exact range3912737to3978273 prime mod lo h
  · exact range3978273to4043809 prime mod (by omega) hi
theorem range4043809to4060193 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4043809≤p) (hi : p<4060193) : Excludes 5687575723 p := by
  by_cases h : p<4052001
  · exact excludes505476 prime mod lo h
  · exact excludes506500 prime mod (by omega) hi
theorem range4060193to4076577 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4060193≤p) (hi : p<4076577) : Excludes 5687575723 p := by
  by_cases h : p<4068385
  · exact excludes507524 prime mod lo h
  · exact excludes508548 prime mod (by omega) hi
theorem range4043809to4076577 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4043809≤p) (hi : p<4076577) : Excludes 5687575723 p := by
  by_cases h : p<4060193
  · exact range4043809to4060193 prime mod lo h
  · exact range4060193to4076577 prime mod (by omega) hi
theorem range4076577to4092961 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4076577≤p) (hi : p<4092961) : Excludes 5687575723 p := by
  by_cases h : p<4084769
  · exact excludes509572 prime mod lo h
  · exact excludes510596 prime mod (by omega) hi
theorem range4092961to4109345 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4092961≤p) (hi : p<4109345) : Excludes 5687575723 p := by
  by_cases h : p<4101153
  · exact excludes511620 prime mod lo h
  · exact excludes512644 prime mod (by omega) hi
theorem range4076577to4109345 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4076577≤p) (hi : p<4109345) : Excludes 5687575723 p := by
  by_cases h : p<4092961
  · exact range4076577to4092961 prime mod lo h
  · exact range4092961to4109345 prime mod (by omega) hi
theorem range4043809to4109345 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4043809≤p) (hi : p<4109345) : Excludes 5687575723 p := by
  by_cases h : p<4076577
  · exact range4043809to4076577 prime mod lo h
  · exact range4076577to4109345 prime mod (by omega) hi
theorem range4109345to4125729 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4109345≤p) (hi : p<4125729) : Excludes 5687575723 p := by
  by_cases h : p<4117537
  · exact excludes513668 prime mod lo h
  · exact excludes514692 prime mod (by omega) hi
theorem range4125729to4142113 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4125729≤p) (hi : p<4142113) : Excludes 5687575723 p := by
  by_cases h : p<4133921
  · exact excludes515716 prime mod lo h
  · exact excludes516740 prime mod (by omega) hi
theorem range4109345to4142113 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4109345≤p) (hi : p<4142113) : Excludes 5687575723 p := by
  by_cases h : p<4125729
  · exact range4109345to4125729 prime mod lo h
  · exact range4125729to4142113 prime mod (by omega) hi
theorem range4142113to4158497 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4142113≤p) (hi : p<4158497) : Excludes 5687575723 p := by
  by_cases h : p<4150305
  · exact excludes517764 prime mod lo h
  · exact excludes518788 prime mod (by omega) hi
theorem range4158497to4174881 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4158497≤p) (hi : p<4174881) : Excludes 5687575723 p := by
  by_cases h : p<4166689
  · exact excludes519812 prime mod lo h
  · exact excludes520836 prime mod (by omega) hi
theorem range4142113to4174881 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4142113≤p) (hi : p<4174881) : Excludes 5687575723 p := by
  by_cases h : p<4158497
  · exact range4142113to4158497 prime mod lo h
  · exact range4158497to4174881 prime mod (by omega) hi
theorem range4109345to4174881 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4109345≤p) (hi : p<4174881) : Excludes 5687575723 p := by
  by_cases h : p<4142113
  · exact range4109345to4142113 prime mod lo h
  · exact range4142113to4174881 prime mod (by omega) hi
theorem range4043809to4174881 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4043809≤p) (hi : p<4174881) : Excludes 5687575723 p := by
  by_cases h : p<4109345
  · exact range4043809to4109345 prime mod lo h
  · exact range4109345to4174881 prime mod (by omega) hi
theorem range3912737to4174881 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3912737≤p) (hi : p<4174881) : Excludes 5687575723 p := by
  by_cases h : p<4043809
  · exact range3912737to4043809 prime mod lo h
  · exact range4043809to4174881 prime mod (by omega) hi
theorem range3650593to4174881 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3650593≤p) (hi : p<4174881) : Excludes 5687575723 p := by
  by_cases h : p<3912737
  · exact range3650593to3912737 prime mod lo h
  · exact range3912737to4174881 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound
